#!/usr/bin/env python3
"""List or extract the top-level declarations of a Lean file (docstring included).

  decls.py list FILE              names, one per line, with their kind and line
  decls.py get FILE NAME...       the text of these declarations, in the order of the file
  decls.py except FILE NAME...    everything after the module docstring, without these declarations
Used to port files from other projects.  It relies on declarations being separated by blank lines
or by the start of a new docstring or declaration in column 0.
"""
import re, sys

START = re.compile(
    r"^(?:/--|@\[|(?:(?:private|protected|public|noncomputable|nonrec|local|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|instance|inductive)\b"
    r"|(?:section|end|namespace|variable|open|attribute|omit|include|/-!|set_option)\b|/-!)")
NAME = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|nonrec|local|scoped)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|instance|inductive)\s+(?:\(priority[^)]*\)\s*)?([^\s:({\[]+)", re.M)


def chunks(text):
    lines, out, cur, comment = text.split("\n"), [], [], False
    pending = False  # the current chunk is still only a docstring, an attribute or `open … in`
    for n, line in enumerate(lines, 1):
        if not comment and START.match(line) and not pending:
            if cur:
                out.append(cur)
            cur = [n]
        if not cur:
            cur = [n]
        cur.append(line)
        if not comment and line.startswith(("/--", "/-!", "/-")):
            comment = "-/" not in line
            kind = line[:3]
            pending = kind == "/--"
        elif comment and "-/" in line:
            comment = False
        elif not comment and (NAME.match(line) or re.match(r"^(?:local |scoped )*(?:notation|infix[lr]?|prefix|postfix|macro|syntax)\b", line)):
            pending = False
        elif not comment and ((line.startswith("@[") and not re.search(r"\bsection\b", line)) or re.match(r"^(omit|open|set_option|variable)\b.* in$", line)):
            pending = True
    out.append(cur)
    res = []
    for c in out:
        body = "\n".join(c[1:]).rstrip()
        stripped = re.sub(r"/-.*?-/", "", body, flags=re.S).lstrip()
        stripped = re.sub(r"^((omit|open|set_option|variable)\b[^\n]* in\s+)+", "", stripped)
        m = NAME.match(stripped)
        res.append((c[0], m.group(1) if m else None, m.group(2) if m else None, body))
    return res


if __name__ == "__main__":
    mode, path, names = sys.argv[1], sys.argv[2], set(sys.argv[3:])
    cs = chunks(open(path, encoding="utf-8").read())
    if mode == "list":
        for n, k, name, _ in cs:
            if name:
                print(n, k, name)
    elif mode == "get":
        missing = names - {c[2] for c in cs}
        if missing:
            sys.exit(f"not found: {sorted(missing)}")
        print("\n\n".join(c[3] for c in cs if c[2] in names))
    else:
        print("\n\n".join(c[3] for c in cs if c[2] not in names))
