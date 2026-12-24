module

public import Mathlib

/-! Definitions and lemmas that the other cases use from another file. -/

@[expose] public section

namespace Cases

/-- A definition that is not needed by any statement. -/
def unused (n : ℕ) : ℕ := n + 1

theorem unused_pos (n : ℕ) : 0 < unused n := Nat.succ_pos n

namespace Sub

theorem helper (n : ℕ) : n ≤ n + 1 := Nat.le_succ n

end Sub

namespace OnlyScoped

attribute [scoped instance] Classical.propDecidable

end OnlyScoped

/-- The doubled number. -/
def double (n : ℕ) : ℕ := 2 * n

/-- A local notation with a docstring, also in another file. -/
local notation "δ" => double

/-- Uses the notation. -/
def quadruple (n : ℕ) : ℕ := δ (δ n)

end Cases
