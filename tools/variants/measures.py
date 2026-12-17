#!/usr/bin/env python3
"""The two distances the variants pilot reports. Pure functions, stdlib only.

H2-Lean (`h2`): how much two certificates differ as terms. The trees are the ones
tools/variants/VariantTerms.lean prints (its docstring gives the normalization). The distance is
the ordered tree edit distance of Zhang and Shasha (SIAM J. Comput. 18(6), 1989), with unit cost
for inserting a node, deleting a node and changing a node's label, divided by the node count of
the larger tree and rounded to 6 places. 0 means the trees are equal. It is not capped at 1: an
edit script may have to delete and insert where the shapes differ (a chain of three nodes and a
root with two leaves are 4 edits apart, 4/3 of the larger tree), so the value lies in [0, 2).
Every comparison with the threshold uses these rounded values.

H1 (`jaccard_distance`): how much two pass sets differ. A pass set is the set of grid points at
which a certificate answers `true`; the distance is 1 - |A ∩ B| / |A ∪ B|, and 0 for two empty
sets.

H2-Lean with operand order ignored (`h2_commutative`): the same distance after the two operands
of each commutative Boolean operator (`&&`, `||`, `∧`, `∨`) have been put in one canonical order in
both trees (`canonical_commutative`). The ordered distance charges a swap of two operands as a
deletion and an insertion; this one charges it nothing. It is reported beside H2-Lean and decides
nothing: the acceptance pipeline does not compute it, and no prompt or repair message holds it.

H2-Py (`h2_python`): the same distance on the canonical syntax trees of two Python renderings
(`python_tree`), in which the names a rendering chose do not appear. It is reported for the
renderings and accepts nothing.

All of these are measurements computed by this file. None is a theorem.

How `ted` spends its time, and why that changes no value. Zhang and Shasha's algorithm does work
in proportion to the product of two sums, one per tree: the sizes of the subtrees at the tree's
key roots. That sum is small for a tree whose large subtrees come first among their siblings and
large for one where they come last, as they do in a Lean term (the body of a `fun`, the last
argument of an application). The edit distance of two trees is the edit distance of their mirror
images: reversing the children of every node in both turns an edit script of one pair into an
edit script of the other at the same cost. So `ted` runs the algorithm on the pair as given or on
the mirrored pair, whichever product is smaller, and returns the same integer either way. It also
returns 0 at once for equal trees, and keeps each result for the life of the process, since the
checks ask for the same pair more than once. Inside one run, the distances of a pair of equal
subtrees are worked out once and copied wherever that pair recurs (`zhang_shasha`), and
`ted_many` has several pairs worked out at once in worker processes. None of this changes a
value: the tests compare each shortcut with the algorithm run plainly. fusion-01's reference tree has 1,822 nodes, against
gsai-01's 316; without this the checks CI runs would not fit its time limit.
"""
from __future__ import annotations

PLACES = 6

# A tree is (label, children), children a tuple of trees: hashable, so tests can memoize on it.
Tree = tuple


def tree_from_json(obj: object) -> Tree:
    """The tree a `TREE` line holds: a JSON array [label, child, ...] with a string label and
    arrays as children. Anything else raises ValueError. Iterative: a deep tree does not meet
    Python's recursion limit."""
    if not isinstance(obj, list) or not obj or not isinstance(obj[0], str):
        raise ValueError("a tree node is a JSON array [label, child, ...] with a string label")
    # Post-order build with an explicit stack of (node, children built so far, next child index).
    stack: list[tuple[list, list, int]] = [(obj, [], 1)]
    done: Tree | None = None
    while stack:
        node, built, i = stack.pop()
        if done is not None:
            built.append(done)
            done = None
        if i < len(node):
            child = node[i]
            if not isinstance(child, list) or not child or not isinstance(child[0], str):
                raise ValueError("a tree node is a JSON array [label, child, ...] with a string label")
            stack.append((node, built, i + 1))
            stack.append((child, [], 1))
        else:
            done = (node[0], tuple(built))
    assert done is not None
    return done


def tree_size(t: Tree) -> int:
    """The number of nodes."""
    n = 0
    stack = [t]
    while stack:
        node = stack.pop()
        n += 1
        stack.extend(node[1])
    return n


def _index(t: Tree) -> tuple[list[str], list[int], list[int]]:
    """Post-order numbering for Zhang-Shasha: each node's label, the index of its leftmost leaf
    descendant, and the key roots (for each leftmost leaf, the highest node that has it), sorted."""
    labels: list[str] = []
    leftmost: list[int] = []
    # (node, next child index, leftmost leaf of the first child once known)
    stack: list[list] = [[t, 0, -1]]
    result = -1  # the leftmost-leaf index of the node just finished
    while stack:
        frame = stack[-1]
        node, i = frame[0], frame[1]
        if i > 0 and frame[2] == -1:
            frame[2] = result
        if i < len(node[1]):
            frame[1] = i + 1
            stack.append([node[1][i], 0, -1])
            continue
        stack.pop()
        index = len(labels)
        labels.append(node[0])
        result = frame[2] if node[1] else index
        leftmost.append(result)
    highest: dict[int, int] = {}
    for i, l in enumerate(leftmost):
        highest[l] = i
    return labels, leftmost, sorted(highest.values())


def mirror(t: Tree) -> Tree:
    """`t` with the children of every node in reverse order. Iterative."""
    done: list[Tree] = []
    stack: list[tuple[Tree, bool]] = [(t, False)]
    while stack:
        node, built = stack.pop()
        if not built:
            stack.append((node, True))
            stack.extend((child, False) for child in node[1])
            continue
        # The children were pushed first to last, so they were built last to first: the last
        # len(node[1]) trees of `done` are the mirrored children, already in mirrored order.
        k = len(node[1])
        kids = tuple(done[len(done) - k:]) if k else ()
        del done[len(done) - k:]
        done.append((node[0], kids))
    return done[0]


def _work(index: tuple[list[str], list[int], list[int]]) -> int:
    """The sum of the sizes of the subtrees at the key roots: Zhang-Shasha's work on a pair of
    trees is in proportion to the product of the two trees' sums."""
    _labels, leftmost, keyroots = index
    return sum(i - leftmost[i] + 1 for i in keyroots)


_TED: dict[tuple[Tree, Tree], int] = {}


def ted(a: Tree, b: Tree) -> int:
    """The ordered tree edit distance of a and b with unit costs (Zhang and Shasha), computed on
    the two trees or on their mirror images, whichever is less work (module docstring): the value
    is the same. Results are kept for the life of the process."""
    key = (a, b)
    if key in _TED:
        return _TED[key]
    if a == b:
        value = 0
    else:
        ia, ib = _index(a), _index(b)
        ja, jb = _index(mirror(a)), _index(mirror(b))
        value = zhang_shasha(ja, jb) if _work(ja) * _work(jb) < _work(ia) * _work(ib) else zhang_shasha(ia, ib)
    _TED[key] = _TED[(b, a)] = value
    return value


def _shapes(index: tuple[list[str], list[int], list[int]]) -> list[int]:
    """For each node, in the post-order numbering of `_index`, a number that is the same for two
    nodes exactly when their subtrees are equal (labels, and children in order)."""
    labels, leftmost, _keyroots = index
    known: dict[tuple, int] = {}
    shape = [0] * len(labels)
    pending: list[int] = []      # finished nodes whose parent has not come yet
    for i, label in enumerate(labels):
        kids = []
        while pending and leftmost[pending[-1]] >= leftmost[i]:
            kids.append(shape[pending.pop()])
        kids.reverse()
        shape[i] = known.setdefault((label, tuple(kids)), len(known))
        pending.append(i)
    return shape


def zhang_shasha(index_a: tuple[list[str], list[int], list[int]], index_b: tuple[list[str], list[int], list[int]]) -> int:
    """Zhang and Shasha's algorithm on two trees given by their `_index`.

    The algorithm fills, for every pair of key roots, the edit distances of the subtrees along the
    two leftmost paths below them. Such a distance depends on nothing but the two subtrees. So when
    a pair of key roots has subtrees equal to those of a pair already done, the distances are
    copied from that pair, place for place, in place of being worked out again. A Lean term repeats
    its small subterms many times (a literal, a type, an instance), so most pairs are copies. The
    values are the ones the algorithm would compute."""
    la, lma, kra = index_a
    lb, lmb, krb = index_b
    shape_a, shape_b = _shapes(index_a), _shapes(index_b)
    # per key root: the offsets, from its leftmost leaf, of the nodes on its leftmost path
    path_a = {i: [x for x in range(i - lma[i] + 1) if lma[lma[i] + x] == lma[i]] for i in kra}
    path_b = {j: [y for y in range(j - lmb[j] + 1) if lmb[lmb[j] + y] == lmb[j]] for j in krb}
    done: dict[tuple[int, int], tuple[int, int]] = {}     # (shape, shape) -> the leftmost leaves of the pair first done
    td = [[0] * len(lb) for _ in range(len(la))]
    for i in kra:
        li = lma[i]
        rows = i - li + 2
        for j in krb:
            lj = lmb[j]
            earlier = done.get((shape_a[i], shape_b[j]))
            if earlier is not None:
                li0, lj0 = earlier
                offsets = path_b[j]
                for x in path_a[i]:
                    source, target = td[li0 + x], td[li + x]
                    for y in offsets:
                        target[lj + y] = source[lj0 + y]
                continue
            done[(shape_a[i], shape_b[j])] = (li, lj)
            cols = j - lj + 2
            fd = [[0] * cols for _ in range(rows)]
            for x in range(1, rows):
                fd[x][0] = x
            first = fd[0]
            for y in range(1, cols):
                first[y] = y
            for x in range(1, rows):
                ni = li + x - 1
                row, above = fd[x], fd[x - 1]
                whole_i = lma[ni] == li
                label, tdi, p = la[ni], td[ni], lma[ni] - li
                for y in range(1, cols):
                    nj = lj + y - 1
                    best = above[y] + 1
                    other = row[y - 1] + 1
                    if other < best:
                        best = other
                    if whole_i and lmb[nj] == lj:
                        other = above[y - 1] + (label != lb[nj])
                        if other < best:
                            best = other
                        tdi[nj] = best
                    else:
                        other = fd[p][lmb[nj] - lj] + tdi[nj]
                        if other < best:
                            best = other
                    row[y] = best
    return td[len(la) - 1][len(lb) - 1]


def zhang_shasha_plain(index_a: tuple[list[str], list[int], list[int]], index_b: tuple[list[str], list[int], list[int]]) -> int:
    """The algorithm with every pair of key roots worked out, none copied: what `zhang_shasha`
    must equal. Kept for the tests, which compare the two; nothing else calls it."""
    la, lma, kra = index_a
    lb, lmb, krb = index_b
    td = [[0] * len(lb) for _ in range(len(la))]
    for i in kra:
        li = lma[i]
        rows = i - li + 2
        for j in krb:
            lj = lmb[j]
            cols = j - lj + 2
            fd = [[0] * cols for _ in range(rows)]
            for x in range(1, rows):
                fd[x][0] = x
            first = fd[0]
            for y in range(1, cols):
                first[y] = y
            for x in range(1, rows):
                ni = li + x - 1
                row, above = fd[x], fd[x - 1]
                whole_i = lma[ni] == li
                label, tdi, p = la[ni], td[ni], lma[ni] - li
                for y in range(1, cols):
                    nj = lj + y - 1
                    best = above[y] + 1
                    other = row[y - 1] + 1
                    if other < best:
                        best = other
                    if whole_i and lmb[nj] == lj:
                        other = above[y - 1] + (label != lb[nj])
                        if other < best:
                            best = other
                        tdi[nj] = best
                    else:
                        other = fd[p][lmb[nj] - lj] + tdi[nj]
                        if other < best:
                            best = other
                    row[y] = best
    return td[len(la) - 1][len(lb) - 1]


def _ted_pair(pair: tuple[Tree, Tree]) -> int:
    return ted(pair[0], pair[1])


def ted_many(pairs: list[tuple[Tree, Tree]], workers: int | None = None) -> None:
    """Work out `ted` for every pair, several at a time in worker processes, and keep the results,
    so that the calls that follow find them. Only the order of the work changes: each value is the
    one `ted` returns. With one processor, one pair to do, or a pool that cannot be started, the
    pairs are simply left for `ted` to do when asked."""
    import concurrent.futures
    import multiprocessing
    import os

    todo = [pair for pair in dict.fromkeys(pairs) if pair not in _TED and pair[0] != pair[1]]
    # the processors this process may use, which can be fewer than the machine has
    available = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else (os.cpu_count() or 1)
    workers = min(workers or available, len(todo))
    if workers < 2:
        return
    try:
        # fork: a worker starts with this module as it is loaded here, under whatever name
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers, mp_context=multiprocessing.get_context("fork")) as pool:
            values = list(pool.map(_ted_pair, todo))
    except (OSError, ValueError, RuntimeError, concurrent.futures.process.BrokenProcessPool):
        return
    for (a, b), value in zip(todo, values):
        _TED[(a, b)] = _TED[(b, a)] = value


def h2(a: Tree, b: Tree) -> float:
    """H2-Lean: `ted` over the larger tree's node count, rounded to PLACES places."""
    return round(ted(a, b) / max(tree_size(a), tree_size(b)), PLACES)


def size_bound(nodes_a: int, nodes_b: int) -> float:
    """What `h2` is at least, for two trees of these node counts, whatever the trees hold: the
    difference of the counts over the larger, rounded as `h2` is. An edit script must delete or
    insert at least that many nodes. A tree much smaller or much larger than another is far from
    it by this bound alone."""
    return round(abs(nodes_a - nodes_b) / max(nodes_a, nodes_b), PLACES)


# The commutative Boolean operators as VariantTerms.lean prints them: `&&` and `||` (Bool.and,
# Bool.or, and their older names), `∧` and `∨`. Each takes two operands.
COMMUTATIVE = ("const:Bool.and", "const:Bool.or", "const:and", "const:or", "const:And", "const:Or")
# The Decidable instances of `p ∧ q` and `p ∨ q`: their arguments are p, q, then the instance of p
# and the instance of q, so a swap of the operands swaps both pairs.
DECIDABLE_PAIRS = ("const:instDecidableAnd", "const:instDecidableOr")


def _serial(t: Tree) -> str:
    """A string that is equal for equal trees: the sort key for operands."""
    out: list[str] = []
    stack: list = [t]
    while stack:
        node = stack.pop()
        if isinstance(node, str):
            out.append(node)
            continue
        out.append(node[0] + "(")
        stack.append(")")
        for child in reversed(node[1]):
            stack.append(child)
    return "\x00".join(out)


def canonical_commutative(t: Tree) -> Tree:
    """`t` with the two operands of every commutative Boolean operator in one canonical order (the
    order of their `_serial` strings, taken after the operands themselves are canonical), and the
    argument pairs of the matching Decidable instances in the same order. Two trees that differ
    only by swapped operands of these operators become equal. Nothing else changes: the number of
    nodes and every label stay, and nested operators are not re-associated."""
    label, children = t
    kids = tuple(canonical_commutative(c) for c in children)
    if label == "app" and kids and not kids[0][1]:
        head = kids[0][0]
        if head in COMMUTATIVE and len(kids) == 3:
            first, second = sorted(kids[1:], key=_serial)
            kids = (kids[0], first, second)
        elif head in DECIDABLE_PAIRS and len(kids) == 5:
            pairs = sorted([(kids[1], kids[3]), (kids[2], kids[4])], key=lambda pair: (_serial(pair[0]), _serial(pair[1])))
            kids = (kids[0], pairs[0][0], pairs[1][0], pairs[0][1], pairs[1][1])
    return (label, kids)


def h2_commutative(a: Tree, b: Tree) -> float:
    """H2-Lean with operand order ignored: `h2` of the two trees after `canonical_commutative`."""
    return h2(canonical_commutative(a), canonical_commutative(b))


def python_tree(source: str) -> Tree:
    """The canonical tree of a Python rendering, for H2-Py: the module's function definitions in
    order, with every name the module chose replaced by where it was introduced, so that renaming
    changes nothing. A function is `f<k>`, its k-th definition; inside a function a parameter is
    `p<i>` and a local `v<j>`, in order of first appearance; a builtin keeps its name. Docstrings
    are dropped. Constants, operators and the shape of the code stay. Helper functions are not
    unfolded into their callers, so, unlike H2-Lean, moving code into a helper does change the
    tree. The text is parsed and never run; it is meant for a rendering that pyadmit has admitted,
    and raises ValueError on a node outside that subset."""
    import ast

    module = ast.parse(source)
    functions = [node for node in module.body if isinstance(node, ast.FunctionDef)]
    function_ids = {f.name: f"f{k}" for k, f in enumerate(functions)}

    def is_doc(stmt: ast.stmt) -> bool:
        return isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant) and isinstance(stmt.value.value, str)

    def function(f: ast.FunctionDef) -> Tree:
        names = {a.arg: f"p{i}" for i, a in enumerate(f.args.args)}

        def name(identifier: str) -> str:
            if identifier in names:
                return names[identifier]
            if identifier in function_ids:
                return function_ids[identifier]
            names[identifier] = f"v{sum(1 for v in names.values() if v.startswith('v'))}"
            return names[identifier]

        def target(node: ast.expr) -> Tree:
            if isinstance(node, ast.Name):
                return (f"name:{name(node.id)}", ())
            if isinstance(node, ast.Tuple):
                return ("tuple", tuple(target(e) for e in node.elts))
            raise ValueError(f"an assignment target of type {type(node).__name__}")

        def expr(node: ast.expr) -> Tree:
            if isinstance(node, ast.BoolOp):
                return (f"bool:{type(node.op).__name__}", tuple(expr(v) for v in node.values))
            if isinstance(node, ast.BinOp):
                return (f"op:{type(node.op).__name__}", (expr(node.left), expr(node.right)))
            if isinstance(node, ast.UnaryOp):
                return (f"op:{type(node.op).__name__}", (expr(node.operand),))
            if isinstance(node, ast.Compare):
                return ("cmp:" + ",".join(type(op).__name__ for op in node.ops),
                        (expr(node.left), *[expr(c) for c in node.comparators]))
            if isinstance(node, ast.IfExp):
                return ("ifexp", (expr(node.test), expr(node.body), expr(node.orelse)))
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                callee = function_ids.get(node.func.id, f"builtin:{node.func.id}")
                return (f"call:{callee}", tuple(expr(a) for a in node.args))
            if isinstance(node, ast.Constant) and type(node.value) in (int, bool):
                return (f"{type(node.value).__name__}:{node.value}", ())
            if isinstance(node, ast.Name):
                builtin = node.id not in names and node.id not in function_ids and isinstance(node.ctx, ast.Load)
                return (f"name:builtin:{node.id}" if builtin and node.id in ("min", "max", "abs", "all", "any") else f"name:{name(node.id)}", ())
            if isinstance(node, (ast.Tuple, ast.List)):
                return ("tuple" if isinstance(node, ast.Tuple) else "list", tuple(expr(e) for e in node.elts))
            raise ValueError(f"an expression of type {type(node).__name__}")

        def block(stmts: list[ast.stmt]) -> tuple[Tree, ...]:
            out = []
            for stmt in stmts:
                if isinstance(stmt, ast.Return) and stmt.value is not None:
                    out.append(("return", (expr(stmt.value),)))
                elif isinstance(stmt, ast.Assign) and len(stmt.targets) == 1:
                    value = expr(stmt.value)        # the value first: it is evaluated before the name exists
                    out.append(("assign", (target(stmt.targets[0]), value)))
                elif isinstance(stmt, ast.If):
                    out.append(("if", (expr(stmt.test), ("then", block(stmt.body)), ("else", block(stmt.orelse)))))
                else:
                    raise ValueError(f"a statement of type {type(stmt).__name__}")
            return tuple(out)

        body = f.body[1:] if f.body and is_doc(f.body[0]) else f.body
        return ("def", ((f"params:{len(f.args.args)}", ()), *block(body)))

    return ("module", tuple(function(f) for f in functions))


def h2_python(a: str, b: str) -> float:
    """H2-Py: `h2` of the canonical trees of two renderings' texts. Reported; it accepts nothing."""
    return h2(python_tree(a), python_tree(b))


def jaccard_distance(a: set, b: set) -> float:
    """H1: 1 - |a ∩ b| / |a ∪ b|, rounded to PLACES places; 0 for two empty sets."""
    union = len(a | b)
    if union == 0:
        return 0.0
    return round(1 - len(a & b) / union, PLACES)
