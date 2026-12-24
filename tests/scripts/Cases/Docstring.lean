module

public import Cases.Base

/-! Commands after the last declaration, and docstrings with a line that begins with a command. -/

@[expose] public section

namespace Cases

/-- A number of the
section of the paper on numbers. The word
end can begin a line too, and also
open let be of closed. -/
def fromSection : ℕ := 3

/-- A structure: its fields that are propositions are not lemmas. -/
structure Bounded (f : ℕ → ℕ) : Prop where
  /-- The bound. -/
  le : ∀ n, f n ≤ fromSection

theorem docstring_main (f : ℕ → ℕ) (h : Bounded f) : f 0 ≤ fromSection := h.le 0

variable (x : Fin (unused 2))

end Cases
