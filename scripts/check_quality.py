#!/usr/bin/env python3
"""The mechanical part of the quality rules of Tau Ceti, read from the sources.
  python3 scripts/check_quality.py [--list] [LIB…]     from the root of the project; default: the libraries of the lakefile,
                                               without the comparator files. --list prints every place.
It does not replace the build without warnings, `#lint in LIB`, the audit of the axioms, nor the search
for duplicates and superfluous hypotheses, which needs a reader. The exit code is 1 if something is found, except for `change`/`show`, which are only counted."""
import pathlib, re, sys, tomllib

args = [a for a in sys.argv[1:] if a != "--list"]; show = "--list" in sys.argv
if not args:
    lake = tomllib.loads(pathlib.Path("lakefile.toml").read_text(encoding="utf-8"))
    args = [l["name"] for l in lake.get("lean_lib", []) if not re.search(r"(Challenge|Solution|Test|Tests)$", l["name"])]
files = [p for a in args for p in [pathlib.Path(a + ".lean"), *sorted(pathlib.Path(a).rglob("*.lean"))] if p.exists()]
if not files: sys.exit("no Lean files found")


def code(text):
    """The text without comments, docstrings and strings, with the same lines."""
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-": depth += 1; i += 2
        elif two == "-/" and depth: depth -= 1; i += 2
        elif depth: out.append("\n" if text[i] == "\n" else ""); i += 1
        elif two == "--":
            while i < len(text) and text[i] != "\n": i += 1
        elif text[i] == '"':
            i += 1
            while i < len(text) and text[i] != '"': i += 2 if text[i] == "\\" else 1
            i += 1; out.append('""')
        else: out.append(text[i]); i += 1
    return "".join(out)


HEAD = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|unsafe|nonrec)\s+)*"
                  r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|example)\b\s*([^\s({\[:]*)")
STOP = re.compile(r"^(?:end|section|namespace|open|variable|omit|include|@\[|/--|/-!|public|noncomputable section|set_option|"
                  r"local|scoped|attribute|universe|import|notation)")
WORDS = {"sorry or admit": r"\b(sorry|admit)\b", "native_decide": r"\bnative_decide\b", "axiom": r"^\s*axiom\s",
         "set_option": r"\bset_option\b", "nolint": r"\bnolint\b", "# commands": r"^\s*#[a-z]",
         "metaprogramming": r"\b(meta import|run_cmd|run_tac|run_meta|by_elab|elab_rules|initialize)\b|^\s*(unsafe|elab|macro|syntax)\s",
         "imports of Lean or Lake": r"^\s*(public\s+)?import\s+(Lean|Lake)\b"}
found = {}
def hit(kind, place): found.setdefault(kind, []).append(place)


total = 0
for p in files:
    text = p.read_text(encoding="utf-8"); lines = text.split("\n"); src = code(text).split("\n")
    root = len(p.parts) == 1
    if not text.startswith("/-\nCopyright") and not root: hit("no copyright header", str(p))
    if "module" not in [l.strip() for l in src[:12]]: hit("not a module", str(p))
    if "/-!" not in text and not root: hit("no module docstring", str(p))
    if len(lines) > 1000: hit("files over 1000 lines", f"{p}: {len(lines)}")
    for n, l in enumerate(lines, 1):
        if len(l) > 100 and not re.match(r"\s*(public\s+)?import\s", l): hit("lines over 100 characters", f"{p}:{n}")
    for n, l in enumerate(src, 1):
        for kind, rx in WORDS.items():
            if re.search(rx, l): hit(kind, f"{p}:{n}: {l.strip()[:80]}")
        m = re.match(r"\s*(?:·\s*)*(change|show)\s", l)
        # the term `show P by …`, `show P from …` proves a small fact and unfolds nothing
        fact = m and m[1] == "show" and re.search(r"\b(by|from)\b", " ".join(src[n - 1:n + 3]).split(":=")[0].split("  · ")[0])
        near = "".join(lines[max(0, n - 2):n + 2])  # a comment in the line before, in the step, or just after it
        if m and not fact and "--" not in near: hit("change/show without a comment", f"{p}:{n}: {l.strip()[:80]}")
    heads = [i for i, l in enumerate(src) if HEAD.match(l)]
    for k, i in enumerate(heads):
        m = HEAD.match(src[i])
        if m[1] not in ("theorem", "lemma", "def", "instance"): continue
        total += m[1] in ("theorem", "lemma")
        j = i + 1
        while j < len(src) and not (lines[j][:1].strip() and (HEAD.match(src[j]) or STOP.match(lines[j]))): j += 1
        block = src[i:j]
        start = next((q for q, l in enumerate(block) if re.search(r":=", l)), None)  # the proof begins after `:=`
        if start is None: continue
        size = sum(1 for l in block[start:] if l.strip())
        if size > 50: hit("proofs over 50 lines", f"{p}:{i + 1}: {m[2]}: {size}")

soft = {"change/show without a comment"}
print(f"{len(files)} files, {total} theorems")
for kind in ["no copyright header", "not a module", "no module docstring", "files over 1000 lines", "lines over 100 characters",
             *WORDS, "proofs over 50 lines", "change/show without a comment"]:
    v = found.get(kind, [])
    print(f"{'ok ' if not v else '-- '} {kind}: {len(v)}")
    for x in (v if show else v[:3] if kind not in soft else []): print("      ", x)
sys.exit(1 if any(v for k, v in found.items() if k not in soft) else 0)
