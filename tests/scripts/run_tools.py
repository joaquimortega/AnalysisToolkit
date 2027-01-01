#!/usr/bin/env python3
"""Tests of the other scripts of `consumer/`, in a small repository made in a temporary folder: no Mathlib, a few
seconds.   tests/scripts/run_tools.py [SCRIPTS]      (default: the folder consumer/)"""
import json, os, pathlib, shutil, subprocess, sys, tempfile

top = pathlib.Path(__file__).resolve().parents[2]
scripts = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else top / "consumer").resolve()
tmp = pathlib.Path(tempfile.mkdtemp(prefix="toolkit-tools-", dir=top / "scratch" if (top / "scratch").exists() else None))
paper = tmp / "MR0000001"
failed = []


def run(*cmd, cwd=paper, **env):
    # No real `lake`: with the packages missing it would clone Mathlib.
    path = f"{tmp / 'bin'}:{os.environ['PATH']}"
    r = subprocess.run([str(c) for c in cmd], cwd=cwd, capture_output=True, text=True, env={**os.environ, "PATH": path, **env})
    return r.returncode, r.stdout + r.stderr


def check(name, ok, output=""):
    print("ok   " if ok else "FAIL ", name)
    if not ok:
        failed.append(name)
        print("      " + "\n      ".join(output.strip().split("\n")[:8]))


def write(path, text, base=paper):
    p = base / path
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(text)


def commit(msg, cwd=paper):
    run("git", "add", "-A", cwd=cwd)
    code, out = run("git", "commit", "-qm", msg, cwd=cwd)
    assert code == 0, out


HEAD = "module\n\n@[expose] public section\n\nnamespace Paper\n\n"
A = HEAD + """/-- A number. -/
def one : Nat := 1

theorem one_eq (n : Nat := 3) : one + n = n + 1 := Nat.add_comm _ _

theorem with_let (n : Nat) : let m := n; m = n := rfl

private theorem helper : one = 1 := rfl

structure Pair where
  first : Nat

end Paper
"""
try:
    write("bin/lake", "#!/bin/sh\necho 'no lake in these tests'\nexit 1\n", tmp)
    os.chmod(tmp / "bin/lake", 0o755)
    write("Paper/A.lean", A)
    write("Paper/Sub/B.lean", "module\n\npublic import Paper.A\n\n@[expose] public section\n\nnamespace Paper.Sub\n\ntheorem deep_name : one = 1 := rfl\n\nend Paper.Sub\n")
    write("Paper.lean", "/- licence -/\nmodule\n\npublic import Paper.A\n")
    write("lakefile.toml", 'name = "Paper"\ndefaultTargets = ["Paper"]\n\n[leanOptions]\nautoImplicit = false\n\n[[require]]\nname = "AnalysisToolkit"\n'
          'git = "https://github.com/joaquimortega/AnalysisToolkit"\nrev = "v0.3.0"\n\n[[lean_lib]]\nname = "Paper"\n[lean_lib.leanOptions]\nweak.linter.missingDocs = true\n')
    shutil.copy(top / "lean-toolchain", paper)
    write(".gitignore", ".lake/\nliterature/\nscratch/\nfixed/\n")
    write("literature/paper.pdf", "x")
    shutil.copytree(scripts, paper / "scripts", ignore=shutil.ignore_patterns("__pycache__"))
    # setup_packages.sh, in a folder with a small release and a small store, before `git init` and in a worktree.
    # The variables that name other folders are not set.
    store, rel = tmp / "store", tmp / "toolkit-releases/v0.3.0"
    (store / "mathlib").mkdir(parents=True)
    write(".lake/build/lib/lean/AnalysisToolkit/A.olean", "", rel)
    (rel / ".lake/packages").symlink_to(store)
    write("lake-manifest.json", json.dumps({"name": "AnalysisToolkit", "packages": []}), rel)
    write(".gitignore", ".lake/\n", rel)
    run("git", "init", "-q", "-b", "main", cwd=rel)
    run("git", "config", "user.name", "Test", cwd=rel)
    run("git", "config", "user.email", "someone@example.org", cwd=rel)
    commit("release", cwd=rel)
    for v in ("TOOLKIT_RELEASES", "TOOLKIT_STORE"):
        os.environ.pop(v, None)

    def linked(folder):
        code, out = run("bash", scripts / "setup_packages.sh", "v0.3.0", cwd=folder)
        p = folder / ".lake/packages"
        ok = code == 0 and (p / "mathlib").resolve() == store / "mathlib" and (p / "AnalysisToolkit").resolve() == rel
        return ok, out
    check("setup_packages: finds the release and its store, before `git init`", *linked(paper))
    plain = tmp / "MR0000002"
    write("lakefile.toml", 'name = "Plain"\n', plain)
    write(".gitignore", ".lake/\nlake-manifest.json\n", plain)
    run("git", "init", "-q", "-b", "main", cwd=plain)
    run("git", "config", "user.name", "Test", cwd=plain)
    run("git", "config", "user.email", "someone@example.org", cwd=plain)
    commit("plain", cwd=plain)
    run("git", "worktree", "add", "-q", "-b", "other", tmp / "wt-MR0000002/other", cwd=plain)
    check("setup_packages: finds them from a worktree", *linked(tmp / "wt-MR0000002/other"))
    shutil.rmtree(paper / ".lake")

    # The tests do not need the store: a stub in the place of setup_packages.sh, and lbuild without packages.
    write("scripts/setup_packages.sh", "#!/bin/sh\nmkdir -p .lake/packages\necho $1 > .lake/tag\n")
    write("scripts/lbuild", "#!/bin/sh\necho 'Build completed successfully'\ntest ! -e BREAK\n")
    run("git", "init", "-q", "-b", "main")
    run("git", "config", "user.name", "Test")
    run("git", "config", "user.email", "someone@example.org")

    # The address of the commits.
    code, out = run("scripts/set_identity.sh")
    mail = run("git", "config", "user.email")[1].strip()
    check("set_identity: no-reply address in a new repository", mail.endswith("@users.noreply.github.com"), out + mail)
    commit("scaffold")
    run("git", "tag", "scaffold-reviewed")

    # project.py: the options of the lakefile
    code, out = run("python3", "scripts/project.py", "options", "Paper/A.lean")
    check("project: options of the library", "-Dweak.linter.missingDocs=true" in out and "-DautoImplicit=false" in out, out)
    code, out = run("python3", "scripts/project.py", "options", "scratch/x.lean")
    check("project: options for a scratch file", "-Dweak.linter.missingDocs=true" in out, out)

    # check_statements.py
    st = lambda *a: run("python3", "scripts/check_statements.py", *a)
    code, out = st()
    check("check_statements: no change", code == 0, out)
    cases = [("a renamed private helper is listed and does not count", "theorem helper", "theorem helper2", 0, "helper"),
             ("a hypothesis after a default value", "n + 1 := Nat.add_comm _ _", "1 + n := rfl", 1, "one_eq"),
             ("a statement with `let`", "m = n := rfl", "n = m := rfl", 1, "with_let"),
             ("the value of a definition", "one : Nat := 1", "one : Nat := 0 + 1", 1, "one"),
             ("a field of a structure", "first : Nat", "first : Int", 1, "Pair"),
             ("a public theorem that is missing", "theorem with_let", "theorem with_let'", 1, "with_let"),
             ("a new variable", "/-- A number. -/", "variable (k : Nat)\n\n/-- A number. -/", 0, "+ variable (k : Nat)")]
    for name, a, b, want, word in cases:
        write("Paper/A.lean", A.replace(a, b))
        code, out = st()
        check(f"check_statements: {name}", A != A.replace(a, b) and code == want and word in out, f"exit {code}\n{out}")
    moved = "theorem with_let (n : Nat) : let m := n; m = n := rfl\n\n"
    write("Paper/A.lean", A.replace(moved, ""))
    write("Paper/C.lean", HEAD + moved + "end Paper\n")
    code, out = st()
    check("check_statements: a theorem that moved to another file", code == 0, out)
    write("Paper/A.lean", A)
    (paper / "Paper/C.lean").unlink()

    check("the compiled Python files are not in `git status`", (paper / "scripts/__pycache__").exists()
          and "__pycache__" not in run("git", "status", "--porcelain")[1], run("git", "status", "--porcelain")[1])

    # check_results.py: a result with a theorem, one that is only in a document, a missing one; references do not count
    write("comparator/challenge.json", json.dumps({"root": "Paper", "theorems": ["Paper.theorem1_1", "Paper.theorem1_12"]}))
    write("scratch/paper.txt", "Theorem 1.1. Let\n  Lemma 2. Let\nBy Lemma 7 this\nLemma 8, we have\nlemma 9] it\nCorollary 1.2 (X). Let\n")
    write("scratch/table.md", "| Lemma 2 | `helper` |\n| Corollary 1.2 | not formalized |\n")
    code, out = run("python3", "scripts/check_results.py", "scratch/paper.txt", "scratch/table.md")
    check("check_results: finds the result that is missing", code == 1 and "3 numbered results, 1 missing" in out and "MISSING corollary 1.2" in out
          and "theorem 1.1: Paper.theorem1_1\n" in out, out)
    shutil.rmtree(paper / "comparator")
    shutil.rmtree(paper / "scratch")

    # check_names.py
    write("NOTEBOOK.md", "`one_eq`, `Paper.Sub.deep_name`, `deep_name`, `Pair.first`, `Paper.Sub.B`, `old_name`\n")
    code, out = run("python3", "scripts/check_names.py", "NOTEBOOK.md")
    check("check_names: subfolders, and an old name", code == 1 and "old_name" in out and "deep_name" not in out and "one_eq" not in out, out)
    (paper / "NOTEBOOK.md").unlink()

    # new_worktree.sh and merge_impl.sh: two branches that add a module, and a renamed private helper
    for t in ("x", "y"):
        code, out = run("scripts/new_worktree.sh", t)
        wt = tmp / "wt-MR0000001" / t
        check(f"new_worktree: {t}", code == 0 and (wt / "literature/paper.pdf").exists() and (wt / ".lake/tag").read_text() == "v0.3.0\n", out)
        write(f"Paper/{t.upper()}.lean", HEAD + f"theorem of_{t} : one = one := rfl\n\nend Paper\n", wt)
        root = (wt / "Paper.lean").read_text()
        (wt / "Paper.lean").write_text(root + f"public import Paper.{t.upper()}\n")
        if t == "x":
            (wt / "Paper/A.lean").write_text(A.replace("theorem helper", "theorem helper2"))
        run("git", "add", "Paper", "Paper.lean", cwd=wt)
        run("git", "commit", "-qm", t, cwd=wt)
        check(f"new_worktree: {t} has nothing left to commit", run("git", "status", "--porcelain", cwd=wt)[1] == "", run("git", "status", "--porcelain", cwd=wt)[1])
    for t in ("x", "y"):
        code, out = run("scripts/merge_impl.sh", t, f"Add {t}")
        check(f"merge_impl: {t}", code == 0 and not (tmp / "wt-MR0000001" / t).exists(), out)
    root = (paper / "Paper.lean").read_text()
    check("merge_impl: the root file has all the modules", root.startswith("/- licence -/") and
          [l for l in root.split("\n") if "import" in l] == [f"public import Paper.{m}" for m in ("A", "Sub.B", "X", "Y")], root)
    run("scripts/new_worktree.sh", "z")
    wt = tmp / "wt-MR0000001/z"
    (wt / "Paper/A.lean").write_text(A.replace("one : Nat := 1", "one : Nat := 2"))
    code, out = run("scripts/merge_impl.sh", "z", "Change")
    check("merge_impl: refuses a worktree with changes that are not committed", code == 1 and "REFUSED" in out, out)
    run("git", "commit", "-qam", "z", cwd=wt)
    code, out = run("scripts/merge_impl.sh", "z", "Change")
    check("merge_impl: keeps the branch if a statement changed", code == 1 and wt.exists(), out)

    # Nothing is committed before the build has passed.
    run("git", "reset", "--merge")
    run("scripts/new_worktree.sh", "v")
    wv = tmp / "wt-MR0000001/v"
    (wv / "Paper/V.lean").write_text(HEAD + "theorem of_v : one = one := rfl\n\nend Paper\n")
    run("git", "add", "Paper", cwd=wv)
    run("git", "commit", "-qm", "v", cwd=wv)
    head = run("git", "rev-parse", "HEAD")[1]
    (paper / "BREAK").touch()
    code, out = run("scripts/merge_impl.sh", "v", "Add V")
    check("merge_impl: a build that fails is not committed", code == 1 and "NOT COMMITTED" in out and run("git", "rev-parse", "HEAD")[1] == head and wv.exists(), out)
    (paper / "BREAK").unlink()
    code, out = run("scripts/merge_impl.sh", "--continue", "v", "Add V")
    check("merge_impl: --continue commits after the repair", code == 0 and run("git", "rev-parse", "HEAD")[1] != head and not wv.exists(), out)

    # A merge that runs in a worktree: it finds the worktree of the other branch by the name of the paper.
    for t in ("base", "part"):
        run("scripts/new_worktree.sh", t)
    base, part = tmp / "wt-MR0000001/base", tmp / "wt-MR0000001/part"
    (part / "Paper/P.lean").write_text(HEAD + "theorem of_p : one = one := rfl\n\nend Paper\n")
    code, out = run("scripts/merge_impl.sh", "part", "Add P", cwd=base)
    check("merge_impl from a worktree: refuses changes that are not committed", code == 1 and "REFUSED" in out, out)
    run("git", "add", "Paper", cwd=part)
    run("git", "commit", "-qm", "P", cwd=part)
    code, out = run("scripts/merge_impl.sh", "part", "Add P", cwd=base, REF="main")
    check("merge_impl from a worktree: merges there and removes the other one", code == 0 and not part.exists() and (base / "Paper/P.lean").exists()
          and not (paper / "Paper/P.lean").exists(), out)

    # make_challenge.py must not write over the root file
    write("comparator/challenge.json", json.dumps({"root": "Paper", "challenge": "PaperChallenge", "solution": "Paper", "theorems": ["Paper.one_eq"]}))
    before = (paper / "Paper.lean").read_text()
    code, out = run("python3", "scripts/make_challenge.py", "comparator/challenge.json")
    check("make_challenge: refuses the root module as solution", code != 0 and "different modules" in out and (paper / "Paper.lean").read_text() == before, out)

    # run_comparator.sh: the parts; `systemd-run` is replaced, so that nothing heavy runs
    names = [f"Paper.t{i}" for i in range(5)]
    write("comparator/config.json", json.dumps({"theorem_names": names}))
    write("bin/systemd-run", '#!/bin/sh\nfor a in "$@"; do c="$a"; done\ncat "$c"; echo "TMPDIR $(echo "$@" | grep -o "TMPDIR=[^ ]*")"\n')
    os.chmod(paper / "bin/systemd-run", 0o755)
    env = {"PATH": f"{paper / 'bin'}:{os.environ['PATH']}", "COMPARATOR_FREE": "0", "COMPARATOR_LOCK": str(tmp / "lock")}
    code, out = run("scripts/run_comparator.sh", "--split", "2", **env)
    log = (paper / "comparator/last_run.log").read_text()
    check("run_comparator: parts that cover the list", code == 0 and "cover all" in out and all(n in log for n in names), out + log)
    check("run_comparator: exports on disk, deleted at the end", f"TMPDIR={paper}/.lake/comparator-tmp" in log and not list((paper / ".lake/comparator-tmp").iterdir()), log)
    code, out = run("scripts/run_comparator.sh", "t1,Paper.t2", **env)
    check("run_comparator: says what is missing", code == 0 and "not in these parts" in out and "Paper.t4" in out, out)
finally:
    shutil.rmtree(tmp, ignore_errors=True)
print("OK" if not failed else f"{len(failed)} test(s) failed")
sys.exit(1 if failed else 0)
