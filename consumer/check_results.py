#!/usr/bin/env python3
"""Compare the numbered results of a paper with the list of main theorems, so that none is forgotten.

  check_results.py PAPER.pdf [DOCUMENT.md …]        (from the root of the paper; it needs `pdftotext`)

The results are the lines of the PDF that begin with `Theorem 1.2`, `Lemma 3`, `Prop. A` … A result is found if a name in
`comparator/challenge.json` contains its kind and number (`theorem1_2`, `lemma3_general`), or if one of the documents has
its number (`Theorem 1.2`, `Thm 1.2`) in a line that also has a name between backquotes. It prints where each one was
found and exits with 1 if some is missing. It is only a help: a PDF can hide a result (two columns, numbers in the
margin), and a name does not say that the statement is the right one. PAPER can also be a text file."""
import json, pathlib, re, subprocess, sys

# Also in French, Spanish and Catalan.
KINDS = {"theorem": "th(?:[eé]or[eè]me?|m)|teorema", "lemma": "lem(?:ma|me|\\b)|lema", "proposition": "prop(?:osition|osici[oó]n?|\\b)",
         "corollary": "cor(?:ollary|ollaire|olario|ol·?lari|\\b)", "conjecture": "conj(?:ecture|etura|\\b)"}
KIND = "|".join(f"(?P<{k}>{p})" for k, p in KINDS.items())
NUMBER = r"(?P<number>[A-Z]\b|(?:[A-Z]\.)?\d+(?:\.\d+)*)"
RESULT = re.compile(rf"(?:{KIND})s?\.?\s*{NUMBER}", re.I)


def results(text, start=False):
    """The triples (kind, number, line) of the text; with `start`, only those at the beginning of a line."""
    for line in text.split("\n"):
        for m in [RESULT.match(line.strip())] if start else RESULT.finditer(line):
            # A line of the text can also begin with a reference: `Lemma 2.1, we have`, `Theorem 3 and`.
            if m and not (start and (line.strip()[0].islower() or re.match(r"\s*(?:,|\]|and\b|or\b|we\b|to\b|in\b|is\b|of\b|for\b|with\b|implies\b)", line.strip()[m.end():]))):
                yield next(k for k in KINDS if m[k]), m["number"].upper(), line.strip()


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    paper = pathlib.Path(sys.argv[1])
    text = (subprocess.run(["pdftotext", "-layout", str(paper), "-"], capture_output=True, text=True, check=True).stdout
            if paper.suffix == ".pdf" else paper.read_text(encoding="utf-8"))
    names = json.loads(pathlib.Path("comparator/challenge.json").read_text(encoding="utf-8"))["theorems"]
    lines = [(d, l) for d in sys.argv[2:] for l in pathlib.Path(d).read_text(encoding="utf-8").split("\n") if "`" in l]
    missing = 0
    found = {}
    for kind, number, line in results(text, start=True):
        found.setdefault((kind, number), line)
    for (kind, number), line in found.items():
        word = re.compile(rf"{kind}_?{re.escape(number.replace('.', '_'))}(?![0-9]|_[0-9])", re.I)
        where = [n for n in names if word.search(n)] or [d for d, l in lines if any((kind, number) == r[:2] for r in results(l))][:1]
        missing += not where
        print(f"{'ok     ' if where else 'MISSING'} {kind} {number}{': ' if where else ''}{', '.join(where) or '     | ' + line[:90]}")
    print(f"{len(found)} numbered results, {missing} missing" + ("" if found else ": look at the text of the PDF"))
    return 1 if missing or not found else 0


if __name__ == "__main__":
    sys.exit(main())
