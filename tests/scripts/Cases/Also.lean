module

public import Mathlib

/-! A coercion: Lean unfolds it, so that no constant of the statement mentions it, but the text of the
statement needs it. Key `also`. -/

@[expose] public section

namespace Cases

/-- A number in a box. -/
structure Box where
  /-- The number. -/
  val : ℕ

/-- Copied only because of the key `also`. -/
instance instCoeBox : CoeOut Box ℕ := ⟨Box.val⟩

theorem also_main (b : Box) : (b : ℕ) + 0 = (b : ℕ) := rfl

end Cases
