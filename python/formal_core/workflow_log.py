"""Log lines that carry text from a validated tree, made safe for a GitHub Actions log.

A CI job may print names and messages from the tree it checks. The runner reads a workflow
command from any line a step prints, in two forms (actions/runner, ActionCommandManager): `::name
args::data` at the start of a line, after leading whitespace, and the legacy `##[name args]data`
anywhere in a line. Printed as is, such text could forge an annotation, mask log text or stop
command processing. So this module builds a line that carries such text, by
`line` (a fixed token, then inert text) or, for a workflow annotation, by
`annotation`. Stdlib only, like the scripts that import it.
"""

# The fixed first word of every plain line: the tree's text never starts a line.
TOKENS = ("PASS", "FAIL", "SUMMARY")


def inert(text: str) -> str:
    """text as the inert content of one log line:
    - a backslash becomes two, and every unprintable character its Python escape, such as \\x1b:
      each whitespace character other than a plain space included (\\t, \\n, \\r, \\x0b, \\u2028),
      and an undecodable byte of a file name (\\udcff);
    - every `##[` becomes `#\\x23[`, and a `::` at the start, after any plain spaces, becomes `\\x3a:`.
    Every escape starts with a backslash, and every backslash starts one, so the original text can be
    read back exactly: two names that differ only in their whitespace stay apart, unless a caller
    or the runner cuts both before they differ (an earlier review: whitespace runs used to
    collapse to one space). No line break is left in the result."""
    text = "".join("\\\\" if c == "\\" else c if c.isprintable() else c.encode("unicode_escape").decode("ascii") for c in text)
    text = text.replace("##[", "#\\x23[")
    lead = len(text) - len(text.lstrip(" "))
    return text[:lead] + "\\x3a" + text[lead + 1 :] if text.startswith("::", lead) else text


def line(token: str, text: str) -> str:
    """One plain log line: a token from TOKENS, a space, then text made inert."""
    if token not in TOKENS:
        raise ValueError(f"log line token {token!r} is not one of {TOKENS}")
    return f"{token} {inert(text)}"


def command_data(text: str) -> str:
    """Escaping for a workflow command's message (@actions/core escapeData)."""
    return text.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")


def command_property(text: str) -> str:
    """Escaping for a workflow command's property value (@actions/core escapeProperty)."""
    return command_data(text).replace(":", "%3A").replace(",", "%2C")


def file_property(path: str) -> str | None:
    """path as an annotation's file= value that the runner reads back as path itself (an earlier review), escaped as @actions/core escapes a property; or None, when no such value is also inert: path
    holds an unprintable character other than CR or LF (a tab, say, which inert escapes), or a
    `##[`. Also None for a path the runner would read back changed: one that ends with a space (it
    trims the property list) or starts with `=` (its split on `=` drops the empty entry)."""
    if not path or "##[" in path or path.endswith(" ") or path.startswith("=") or not all(c.isprintable() or c in "\r\n" for c in path):
        return None
    return command_property(path)


def annotation(level: str, file: str | None, message: str, title: str | None = None) -> str:
    """A `::<level> file=<file>,title=<title>::<message>` workflow command, the one kind of line meant
    to start with `::`. file is the path the annotation names, given exactly (file_property), and left
    out when it is None or cannot be given exactly; an annotation without a file belongs to the run,
    not to a file. title, left out when None, and message are made inert. Every part is escaped as
    @actions/core does, so none can end the command early or carry a `##[` command of its own."""
    if level not in ("notice", "warning", "error"):
        raise ValueError(f"annotation level {level!r} is not notice, warning or error")
    props = [f"file={exact}"] if file is not None and (exact := file_property(file)) is not None else []
    props += [f"title={command_property(inert(title))}"] if title is not None else []
    return f"::{level}{' ' + ','.join(props) if props else ''}::{command_data(inert(message))}"
