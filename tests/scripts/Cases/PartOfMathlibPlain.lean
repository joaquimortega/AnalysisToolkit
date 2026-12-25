import Mathlib.Order.CompleteLattice.Basic

/-! As `PartOfMathlib`, in a file that is not a `module`. -/

namespace Cases

/-- The order of a complete lattice. -/
def BelowPlain {α : Type*} [CompleteLattice α] (a b : α) : Prop := a ≤ b

end Cases
