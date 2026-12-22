#!/usr/bin/env python3
"""Write AnalysisToolkit.lean, which imports every module of the library."""
import pathlib
root = pathlib.Path(__file__).resolve().parent.parent
mods = sorted(".".join(p.relative_to(root).with_suffix("").parts) for p in (root / "AnalysisToolkit").rglob("*.lean"))
(root / "AnalysisToolkit.lean").write_text("module\n\n" + "".join(f"public import {m}\n" for m in mods))
