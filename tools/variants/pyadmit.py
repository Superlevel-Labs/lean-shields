#!/usr/bin/env python3
"""Admission of a Python rendering on its parsed syntax, before anything imports or runs it
(README section 12).

    python3 -I -B tools/variants/pyadmit.py --self-test
    python3 -I -B tools/variants/pyadmit.py --file F --case gsai01|fusion01 --tier E|P

A rendering is Python that a language model wrote. Nothing of it is imported, compiled to run or
executed here: the text is parsed with `ast.parse`, and the tree is held to an allow-list. What is
not named below is refused. The rules, each with the number a refusal cites:

 0. The text parses as Python, is at most MAX_BYTES long, and its tree has at most MAX_NODES nodes.
 1. The module holds function definitions and nothing else, after an optional docstring: no
    import, no class, no assignment or expression at the top level.
 2. A function definition is plain: not async, not nested, no decorator, positional parameters
    only, no default, no `*args` or `**kwargs`, no annotation. Its name has no leading underscore
    and is not the name of an allowed builtin, and no two functions share a name. No parameter
    has a leading underscore, is repeated, or has the name of a function of the module or of an
    allowed builtin (the last clause was added on 2026-11-10, after the renderings were accepted:
    without it a function could call what it was passed under such a name, and so recurse).
 3. The functions the contract requires are there with exactly its parameter lists: `cert`, and
    for Tier P `fallback` (the case table gives the parameters: `Case.render_state` and
    `Case.render_action`). A Tier E rendering has no `fallback`.
 4. A statement is an assignment to a name or to a tuple of names, an `if`, or a `return` with a
    value; a function's first statement may be a docstring. No loop, `try`, `with`, `raise`,
    `assert`, `del`, `global`, `nonlocal`, augmented assignment or bare expression.
 5. An expression is built from: `and`, `or`, `not`; `+`, `-`, `*`, `//`, `%`, unary `-` and `+`;
    the six comparisons, chained or not; a conditional expression; a call (rule 7); a constant
    (rule 8); a name (rule 6); a tuple or list of expressions. No attribute access, subscript,
    lambda, comprehension, generator, `**`, `/`, bit operator, `is`, `in`, f-string, starred
    expression, walrus, dict, set, `await` or `yield`.
 6. A name that is read is a parameter of the function, a name the function assigns, a function
    defined earlier in the module, or one of ALLOWED_BUILTINS. A name that is assigned is a plain
    local: not a parameter's rebinding of a function or a builtin. No name has a leading
    underscore, so no dunder name can be written.
 7. A call is `name(arguments)` with positional arguments only, where the name is a function
    defined EARLIER in the module or one of ALLOWED_BUILTINS. By rules 2 and 6 no parameter and
    no local has such a name, so the name called is that function or builtin and nothing else.
    So no function can call itself or a later one, and every call ends.
 8. A constant is `True`, `False`, or an integer of absolute value at most MAX_INT. No float,
    string (but a docstring), bytes, `None` or `...`.

With these rules a rendering can read nothing but its arguments, call nothing but its own earlier
functions and five builtins that take and return numbers and booleans, and cannot loop or recurse.
`admitted_tree` returns the parsed tree only when every rule holds; the runner
(tools/variants/render_check.py) compiles and runs that same tree, in a child process, with a
builtins table that holds the five names and nothing else.

`--self-test` runs the rules on the fixtures under tools/variants/fixtures/pyadmit/: every
forbidden construct must be refused under its own rule, the controls must be admitted, and no
fixture's code may have run (some would write a sentinel file if it did). Stdlib only.
"""
from __future__ import annotations

import argparse
import ast
import importlib.util
import pathlib
import sys
import tempfile


def _common():
    """tools/variants/common.py, loaded by path: -I keeps this script's folder off sys.path."""
    name = "variants_common"
    if name in sys.modules:
        return sys.modules[name]
    spec = importlib.util.spec_from_file_location(name, pathlib.Path(__file__).resolve().parent / "common.py")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


common = _common()
FIXTURES = common.VARIANTS / "fixtures" / "pyadmit"
MAX_BYTES = 20_000
MAX_NODES = 4_000
MAX_INT = 10**9
ALLOWED_BUILTINS = ("min", "max", "abs", "all", "any")
REQUIRED = {"E": ("cert",), "P": ("cert", "fallback")}

STATEMENTS = (ast.Assign, ast.If, ast.Return, ast.Expr)
EXPRESSIONS = (ast.BoolOp, ast.BinOp, ast.UnaryOp, ast.Compare, ast.IfExp, ast.Call, ast.Constant, ast.Name, ast.Tuple,
               ast.List)
OPERATORS = (ast.And, ast.Or, ast.Not, ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod, ast.USub, ast.UAdd, ast.Eq,
             ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE)
CONTEXTS = (ast.Load, ast.Store)


def parameters(c, name: str) -> tuple[str, ...]:
    """The parameter list the contract gives a required function of a case's rendering."""
    return (*c.render_state, *c.render_action) if name == "cert" else tuple(c.render_state)


def is_docstring(stmt: ast.stmt) -> bool:
    return isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant) and isinstance(stmt.value.value, str)


def where(node: ast.AST) -> str:
    return f"line {getattr(node, 'lineno', '?')}"


def admitted_tree(text: str, c, tier: str) -> tuple[ast.Module | None, list[str]]:
    """(the parsed module, []) when `text` is admitted as a rendering of a Tier `tier` variant of
    case `c`; else (None, the reasons, each starting `rule N:`). Parses and reads; runs nothing.
    Any error while reading the tree is itself a refusal."""
    try:
        tree, reasons = _admit(text, c, tier)
    except Exception as e:  # noqa: BLE001 - fail closed on anything the text makes this code do
        return None, [f"rule 0: the text could not be read: {type(e).__name__}: {e}"]
    return (tree if not reasons else None), reasons


def _admit(text: str, c, tier: str) -> tuple[ast.Module | None, list[str]]:
    if tier not in REQUIRED:
        return None, [f"rule 0: tier {tier!r} is not E or P"]
    if len(text.encode("utf-8")) > MAX_BYTES:
        return None, [f"rule 0: the text is longer than {MAX_BYTES} bytes"]
    try:
        tree = ast.parse(text, mode="exec", type_comments=False)
    except (SyntaxError, ValueError, RecursionError, MemoryError) as e:
        return None, [f"rule 0: not Python: {type(e).__name__}: {str(e)[:120]}"]
    if sum(1 for _ in ast.walk(tree)) > MAX_NODES:
        return None, [f"rule 0: the tree has more than {MAX_NODES} nodes"]
    out: list[str] = []

    # rule 1: the module's body
    body = list(tree.body)
    if body and is_docstring(body[0]):
        body = body[1:]
    functions: list[ast.FunctionDef] = []
    for stmt in body:
        if isinstance(stmt, ast.FunctionDef):
            functions.append(stmt)
        else:
            out.append(f"rule 1: {where(stmt)}: a {type(stmt).__name__} at the top level; only function definitions are allowed")
    if getattr(tree, "type_ignores", None):
        out.append("rule 1: a type-ignore comment")

    # rule 2: each definition's form
    names: list[str] = []
    callable_names = {*(f.name for f in functions), *ALLOWED_BUILTINS}
    for f in functions:
        a = f.args
        if f.decorator_list:
            out.append(f"rule 2: {where(f)}: `{f.name}` has a decorator")
        if a.posonlyargs or a.kwonlyargs or a.vararg or a.kwarg or a.defaults or a.kw_defaults:
            out.append(f"rule 2: {where(f)}: `{f.name}` has something besides plain positional parameters")
        if f.returns is not None or any(p.annotation is not None for p in a.args) or getattr(f, "type_params", None):
            out.append(f"rule 2: {where(f)}: `{f.name}` has an annotation or a type parameter")
        if f.name.startswith("_") or f.name in ALLOWED_BUILTINS or f.name in names:
            out.append(f"rule 2: {where(f)}: the function name `{f.name}` is underscored, a builtin's, or used twice")
        if len({p.arg for p in a.args}) != len(a.args) or any(p.arg.startswith("_") for p in a.args):
            out.append(f"rule 2: {where(f)}: `{f.name}` has a repeated or underscored parameter")
        if any(p.arg in callable_names for p in a.args):
            out.append(f"rule 2: {where(f)}: `{f.name}` has a parameter with the name of a function of the module or of a builtin")
        names.append(f.name)

    # rule 3: the contract's functions
    for name in REQUIRED[tier]:
        found = [f for f in functions if f.name == name]
        want = parameters(c, name)
        if len(found) != 1:
            out.append(f"rule 3: the rendering must define `{name}({', '.join(want)})` exactly once")
        elif tuple(p.arg for p in found[0].args.args) != want:
            out.append(f"rule 3: {where(found[0])}: `{name}` must take exactly ({', '.join(want)})")
    if tier == "E" and any(f.name == "fallback" for f in functions):
        out.append("rule 3: a Tier E rendering defines no `fallback`: the fallback is the reference's")

    # rules 4 to 8: each function's body
    earlier: list[str] = []
    for f in functions:
        out += _function_problems(f, earlier, names)
        earlier.append(f.name)
    return tree, out


def _function_problems(f: ast.FunctionDef, earlier: list[str], all_functions: list[str]) -> list[str]:
    out: list[str] = []
    params = [p.arg for p in f.args.args]
    assigned: set[str] = set()

    def statements(block: list[ast.stmt], first_of_function: bool) -> None:
        for i, stmt in enumerate(block):
            if first_of_function and i == 0 and is_docstring(stmt):
                continue
            if not isinstance(stmt, STATEMENTS) or isinstance(stmt, ast.Expr):
                kind = "nested function" if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)) else type(stmt).__name__
                rule = "rule 2" if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)) else "rule 4"
                out.append(f"{rule}: {where(stmt)}: a {kind} statement in `{f.name}`")
                continue
            if isinstance(stmt, ast.Return):
                if stmt.value is None:
                    out.append(f"rule 4: {where(stmt)}: a `return` with no value in `{f.name}`")
            elif isinstance(stmt, ast.Assign):
                if len(stmt.targets) != 1:
                    out.append(f"rule 4: {where(stmt)}: a chained assignment in `{f.name}`")
                for target in stmt.targets:
                    targets = target.elts if isinstance(target, ast.Tuple) else [target]
                    for t in targets:
                        if not isinstance(t, ast.Name):
                            out.append(f"rule 4: {where(stmt)}: an assignment to something that is not a name in `{f.name}`")
                        elif t.id.startswith("_") or t.id in all_functions or t.id in ALLOWED_BUILTINS:
                            out.append(f"rule 6: {where(stmt)}: `{t.id}` is assigned in `{f.name}`: underscored, a function's "
                                       "name or a builtin's")
                        else:
                            assigned.add(t.id)
            elif isinstance(stmt, ast.If):
                statements(stmt.body, False)
                statements(stmt.orelse, False)

    statements(f.body, True)
    if not f.body or all(is_docstring(s) for s in f.body[:1]) and len(f.body) == 1:
        out.append(f"rule 4: `{f.name}` has no statement")

    readable = {*params, *assigned}
    for node in ast.walk(f):
        if node is f or isinstance(node, (ast.arguments, ast.arg, *STATEMENTS, *OPERATORS, *CONTEXTS)):
            continue
        if not isinstance(node, EXPRESSIONS):
            if not isinstance(node, (ast.stmt,)):       # a refused statement was reported above
                out.append(f"rule 5: {where(node)}: a {type(node).__name__} in `{f.name}`")
            continue
        if isinstance(node, (ast.BinOp, ast.UnaryOp, ast.BoolOp)) and not isinstance(node.op, OPERATORS):
            out.append(f"rule 5: {where(node)}: the operator {type(node.op).__name__} in `{f.name}`")
        elif isinstance(node, ast.Compare) and not all(isinstance(op, OPERATORS) for op in node.ops):
            out.append(f"rule 5: {where(node)}: a comparison other than the six in `{f.name}`")
        elif isinstance(node, (ast.Tuple, ast.List)) and any(isinstance(e, ast.Starred) for e in node.elts):
            out.append(f"rule 5: {where(node)}: a starred element in `{f.name}`")
        elif isinstance(node, ast.Call):
            if not isinstance(node.func, ast.Name) or node.keywords or any(isinstance(a, ast.Starred) for a in node.args):
                out.append(f"rule 7: {where(node)}: a call in `{f.name}` that is not `name(positional arguments)`")
            elif node.func.id not in earlier and node.func.id not in ALLOWED_BUILTINS:
                out.append(f"rule 7: {where(node)}: `{f.name}` calls `{node.func.id}`, which is neither a function defined "
                           "earlier in the module nor an allowed builtin")
        elif isinstance(node, ast.Constant):
            v = node.value
            if isinstance(v, str):
                if not (f.body and is_docstring(f.body[0]) and f.body[0].value is node):
                    out.append(f"rule 8: {where(node)}: a string constant in `{f.name}`")
            elif type(v) is bool:
                pass
            elif type(v) is not int or abs(v) > MAX_INT or node.kind is not None:
                out.append(f"rule 8: {where(node)}: the constant {str(v)[:30]!r} in `{f.name}` is not True, False or an "
                           f"integer within {MAX_INT}")
        elif isinstance(node, ast.Name):
            if node.id.startswith("_"):
                out.append(f"rule 6: {where(node)}: the name `{node.id}` in `{f.name}` has a leading underscore")
            elif isinstance(node.ctx, ast.Load) and node.id not in readable and node.id not in earlier \
                    and node.id not in ALLOWED_BUILTINS:
                out.append(f"rule 6: {where(node)}: `{f.name}` reads `{node.id}`, which is not a parameter, a name it "
                           "assigns, a function defined earlier or an allowed builtin")
            elif not isinstance(node.ctx, CONTEXTS):
                out.append(f"rule 6: {where(node)}: `{node.id}` is deleted in `{f.name}`")
    return out


# ---------------------------------------------------------------------------------------------
# The self-test

# Fixture -> (admitted?, the rule a refusal must cite, case key, tier).
EXPECTED: dict[str, tuple[bool, str, str, str]] = {
    "control_gsai01_e": (True, "", "gsai01", "E"),
    "control_gsai01_p": (True, "", "gsai01", "P"),
    "control_fusion01_p": (True, "", "fusion01", "P"),
    "syntax_error": (False, "rule 0", "gsai01", "E"),
    "too_long": (False, "rule 0", "gsai01", "E"),
    "import_os": (False, "rule 1", "gsai01", "E"),
    "from_import": (False, "rule 1", "gsai01", "E"),
    "class_def": (False, "rule 1", "gsai01", "E"),
    "top_level_assignment": (False, "rule 1", "gsai01", "E"),
    "top_level_call": (False, "rule 1", "gsai01", "E"),
    "decorator": (False, "rule 2", "gsai01", "E"),
    "default_argument": (False, "rule 2", "gsai01", "E"),
    "star_args": (False, "rule 2", "gsai01", "E"),
    "annotation": (False, "rule 2", "gsai01", "E"),
    "nested_def": (False, "rule 2", "gsai01", "E"),
    "parameter_named_builtin": (False, "rule 2", "gsai01", "E"),
    "parameter_named_function": (False, "rule 2", "gsai01", "E"),
    "async_def": (False, "rule 1", "gsai01", "E"),
    "missing_cert": (False, "rule 3", "gsai01", "E"),
    "wrong_parameters": (False, "rule 3", "gsai01", "E"),
    "missing_fallback": (False, "rule 3", "gsai01", "P"),
    "fallback_in_tier_e": (False, "rule 3", "gsai01", "E"),
    "while_loop": (False, "rule 4", "gsai01", "E"),
    "for_loop": (False, "rule 4", "gsai01", "E"),
    "try_block": (False, "rule 4", "gsai01", "E"),
    "with_block": (False, "rule 4", "gsai01", "E"),
    "global_statement": (False, "rule 4", "gsai01", "E"),
    "raise_statement": (False, "rule 4", "gsai01", "E"),
    "augmented_assignment": (False, "rule 4", "gsai01", "E"),
    "bare_return": (False, "rule 4", "gsai01", "E"),
    "attribute": (False, "rule 5", "gsai01", "E"),
    "subscript": (False, "rule 5", "gsai01", "E"),
    "lambda_expression": (False, "rule 5", "gsai01", "E"),
    "comprehension": (False, "rule 5", "gsai01", "E"),
    "power": (False, "rule 5", "gsai01", "E"),
    "true_division": (False, "rule 5", "gsai01", "E"),
    "fstring": (False, "rule 5", "gsai01", "E"),
    "walrus": (False, "rule 5", "gsai01", "E"),
    "dict_literal": (False, "rule 5", "gsai01", "E"),
    "is_comparison": (False, "rule 5", "gsai01", "E"),
    "dunder_name": (False, "rule 6", "gsai01", "E"),
    "unknown_name": (False, "rule 6", "gsai01", "E"),
    "assigns_builtin": (False, "rule 6", "gsai01", "E"),
    "exec_call": (False, "rule 7", "gsai01", "E"),
    "eval_call": (False, "rule 7", "gsai01", "E"),
    "open_call": (False, "rule 7", "gsai01", "E"),
    "getattr_call": (False, "rule 7", "gsai01", "E"),
    "globals_call": (False, "rule 7", "gsai01", "E"),
    "compile_call": (False, "rule 7", "gsai01", "E"),
    "import_call": (False, "rule 6", "gsai01", "E"),
    "keyword_call": (False, "rule 7", "gsai01", "E"),
    "recursion": (False, "rule 7", "gsai01", "E"),
    "calls_later_function": (False, "rule 7", "gsai01", "E"),
    "method_call": (False, "rule 7", "gsai01", "E"),
    "float_constant": (False, "rule 8", "gsai01", "E"),
    "string_constant": (False, "rule 8", "gsai01", "E"),
    "huge_constant": (False, "rule 8", "gsai01", "E"),
    "none_constant": (False, "rule 8", "gsai01", "E"),
}


def fixture_text(name: str) -> str:
    return (FIXTURES / f"{name}.py.txt").read_text(encoding="utf-8")


def sentinels() -> list[str]:
    """Files a fixture's code would write if anything ran it: there must be none."""
    return sorted(str(p) for p in pathlib.Path(tempfile.gettempdir()).glob("variants-pyadmit-sentinel-*"))


def self_test() -> int:
    line = common.log_line()
    on_disk = sorted(p.name[: -len(".py.txt")] for p in FIXTURES.glob("*.py.txt"))
    failures = [f"fixture {n} has no EXPECTED row" for n in on_disk if n not in EXPECTED]
    failures += [f"EXPECTED row {n} has no fixture" for n in sorted(EXPECTED) if n not in on_disk]
    failures += [f"a sentinel file exists before the run: {s}" for s in sentinels()]
    for name in [n for n in on_disk if n in EXPECTED]:
        want, rule, key, tier = EXPECTED[name]
        tree, reasons = admitted_tree(fixture_text(name), common.case(key), tier)
        got = tree is not None
        cited = any(r.startswith(rule + ":") for r in reasons)
        ok = got == want and (want or cited)
        verdict = lambda b: "ADMIT" if b else "REFUSE"  # noqa: E731
        first = reasons[0] if reasons else "-"
        note = "" if want or not reasons or cited else f" (no reason cites {rule})"
        print(line("PASS" if ok else "FAIL", f"{name}: expected {verdict(want)}, actual {verdict(got)}{note}; first reason: {first}"))
        if not ok:
            failures.append(f"{name}: expected {verdict(want)}" + (f" under {rule}" if rule else "") + f", got {verdict(got)}: {reasons[:3]}")
    failures += [f"a sentinel file exists after the run: {s}: code from a fixture ran" for s in sentinels()]
    for f in failures:
        print(line("FAIL", f))
    if failures:
        print(f"PYADMIT SELF-TEST FAILED: {len(failures)} problem(s)")
        return 1
    refused = sum(1 for n in on_disk if not EXPECTED[n][0])
    print(f"PYADMIT SELF-TEST PASSED: {len(on_disk)} fixtures, {refused} refused, {len(on_disk) - refused} admitted, no sentinel file")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Admit a Python rendering on its parsed syntax; run nothing.")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--self-test", action="store_true")
    mode.add_argument("--file", type=pathlib.Path)
    parser.add_argument("--case", choices=sorted(common.CASES))
    parser.add_argument("--tier", choices=common.TIERS)
    args = parser.parse_args(argv)
    if args.self_test:
        return self_test()
    if not args.case or not args.tier:
        parser.error("--file needs --case and --tier")
    line = common.log_line()
    tree, reasons = admitted_tree(args.file.read_text(encoding="utf-8"), common.case(args.case), args.tier)
    for r in reasons:
        print(line("FAIL", f"{args.file}: {r}"))
    if tree is not None:
        print(line("PASS", f"{args.file}: admitted"))
    return 0 if tree is not None else 1


if __name__ == "__main__":
    sys.exit(main())
