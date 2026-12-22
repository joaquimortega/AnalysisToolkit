#!/usr/bin/env python3
"""Generate the self-contained challenge file of a paper that depends on AnalysisToolkit.

  make_challenge.py CONFIG.json

CONFIG.json: {"root": "MyPaper", "challenge": "MyPaperChallenge", "solution": "MyPaperSolution",
              "theorems": ["MyPaper.main_theorem", …]}
Optional: "prefixes" (module prefixes whose definitions are copied; default: the root,
AnalysisToolkit and TauCeti), "config" (default comparator/config.json).

Run from the root of the paper, after building it (packages may be read-only).  The challenge file
imports only Mathlib; it contains, in the order of the imports, the definitions of the paper, of
AnalysisToolkit and of Tau Ceti that the statements need, with the `namespace`, `section`, `open` and
`variable` commands of their files, and the statements with `sorry`.  Everything is copied from the
sources by position, nothing by hand; `lake comparator` then compares the elaborated constants.
The comparison is exact, down to the instances and to the height of each definition. Hence the
challenge is a `module` like the sources, and the library imports the whole of Mathlib.
"""
import json, pathlib, re, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
cfg = json.load(open(sys.argv[1]))
root = cfg["root"]
prefixes = cfg.get("prefixes", [root, "AnalysisToolkit", "TauCeti"])


def deps(mod, prefs, thms):
    r = subprocess.run(["lake", "env", "lean", "--run", str(HERE / "ChallengeDeps.lean"), mod, ",".join(prefs), *thms],
                       capture_output=True, text=True)
    if r.returncode:
        sys.exit(r.stderr + r.stdout)
    sys.stderr.write(r.stderr)
    return [l.split("\t") for l in r.stdout.splitlines()]


def source(mod):
    rel = pathlib.Path(*mod.split(".")).with_suffix(".lean")
    for base in [pathlib.Path("."), pathlib.Path(".lake/packages") / mod.split(".")[0]]:
        if (base / rel).exists():
            return (base / rel).read_text(encoding="utf-8")
    sys.exit(f"no source for {mod}")


# Lean gives a name to the small proofs inside a definition (`foo._proof_1`) and uses it again for the
# same proof later in the same file. The definitions come from several files, so the cache of these
# names is emptied where a new file starts: otherwise the constants would not match.
RESET = "run_cmd Lean.modifyEnv (Lean.Meta.auxLemmasExt.setState · {})"

KEEP = re.compile(r"^(namespace|section|end|open|variable|universe|(public |noncomputable |@\[expose\] )*section|local notation|local infix)\b")


def skeleton(mod, keep, decls, sorry=()):
    """The file `mod` with only the declarations at the line ranges `keep`, and `sorry` as proofs."""
    lines = source(mod).split("\n")
    spans = {}
    for a, b in decls:
        spans[a] = max(b, spans.get(a, 0))
    out, n, comment = [], 1, False
    while n <= len(lines):
        if n in spans:
            block = lines[n - 1:spans[n]]
            if (n, "s") in sorry:
                block = statement(block)
            if n in keep or (n, "s") in sorry:
                out += block + [""]
            n = spans[n] + 1
            continue
        line = lines[n - 1]
        if comment or line.startswith("/-"):
            comment = "-/" not in line
        elif KEEP.match(line) and " in" != line[-3:]:
            cmd = [line]
            while n < len(lines) and lines[n].startswith("  ") and n + 1 not in spans:
                cmd.append(lines[n]); n += 1
            out += ["\n".join(cmd), ""]
        n += 1
    text = "\n".join(out)
    # Close the sections that the file leaves open.
    opened = []
    for l in text.split("\n"):
        if m := re.match(r"^(?:@\[expose\] |public |noncomputable )*section\b\s*(\S*)", l):
            opened.append(m.group(1))
        elif m := re.match(r"^namespace\s+(\S+)", l):
            opened.append(m.group(1))
        elif re.match(r"^end\b", l):
            opened.pop()
    # Drop the inner sections in which no declaration is left.
    empty = re.compile(r"^section( \S+)?\n(?:\n|(?:open|variable|universe)\b[^\n]*\n(?:  [^\n]*\n)*)*end\1\n", re.M)
    while empty.search(text):
        text = empty.sub("", text)
    text += "".join(f"\nend {x}".rstrip() + "\n" for x in reversed(opened))
    return f"{RESET}\n\nsection\n\n{text}\nend\n"


def statement(block):
    """Replace the proof (after the first `:=` outside brackets) by `sorry`."""
    text, depth, i = "\n".join(block), 0, 0
    start = re.search(r"\b(theorem|lemma)\b", re.sub(r"/--.*?-/", lambda m: " " * len(m[0]), text, flags=re.S)).end()
    for i in range(start, len(text)):
        c = text[i]
        if c in "([{⟨": depth += 1
        elif c in ")]}⟩": depth -= 1
        elif depth == 0 and text.startswith(":=", i):
            before = text[start:i].split("\n")[-1]
            if not re.search(r"\b(let|have)\b[^;]*$", before):
                return (text[:i] + ":= by\n  sorry").split("\n")
    sys.exit("no proof found in:\n" + text)


out = deps(root, prefixes, cfg["theorems"])
need = {}
for r in out:
    if r[0] == "need":
        _, kind, name, mod, a, b = r
        if kind in ("theorem", "axiom"):
            sys.exit(f"the definitions need the {kind} {name} ({mod}): add it by hand or restate the definition")
        need.setdefault(mod, set()).add(int(a))
order = [r[1] for r in out if r[0] == "order"]
decls = {}
for r in out:
    if r[0] == "decl":
        decls.setdefault(r[2], []).append((int(r[3]), int(r[4])))
parts = [skeleton(m, need[m], decls[m]) for m in order]
# The theorems themselves, by position in their modules.
q = subprocess.run(["lake", "env", "lean", "--run", str(HERE / "ChallengeDeps.lean"), "--where", root, *cfg["theorems"]],
                   capture_output=True, text=True)
if q.returncode:
    sys.exit(q.stderr + q.stdout)
where, all_decls = {}, {}
for r in (l.split("\t") for l in q.stdout.splitlines()):
    if r[0] == "where":
        where.setdefault(r[2], []).append(int(r[3]))
    elif r[0] == "decl":
        all_decls.setdefault(r[2], []).append((int(r[3]), int(r[4])))
for m in [r.split("\t")[1] for r in q.stdout.splitlines() if r.startswith("order")]:
    parts.append(skeleton(m, set(), all_decls[m], {(a, "s") for a in where[m]}))
text = (f"module\n\npublic import Mathlib\n\n/-!\n# Self-contained statements of the main theorems of `{root}`\n\n"
        "Generated by `make_challenge.py` of AnalysisToolkit: do not edit. The definitions are copied from the\n"
        "sources of the project and of its libraries. The lines `run_cmd` separate the parts that come from\n"
        "different files: they empty a cache of names of auxiliary proofs, and add nothing.\n-/\n\n" + "\n".join(parts))
text = re.sub(r"\n{3,}", "\n\n", text)
pathlib.Path(cfg["challenge"] + ".lean").write_text(text, encoding="utf-8")
pathlib.Path(cfg["solution"] + ".lean").write_text(f"import {root}\n", encoding="utf-8")
c = pathlib.Path(cfg.get("config", "comparator/config.json"))
c.parent.mkdir(exist_ok=True)
c.write_text(json.dumps({"challenge_module": cfg["challenge"], "solution_module": cfg["solution"],
                         "theorem_names": cfg["theorems"],
                         "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}, indent=2) + "\n")
print(f"{cfg['challenge']}.lean: {len(order)} modules with definitions, {len(cfg['theorems'])} theorems")
