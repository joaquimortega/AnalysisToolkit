module

public import Mathlib.Order.CompleteLattice.Basic

/-! A file that imports a small part of Mathlib: Lean finds the order of a complete lattice in another way than
with the instances of the rest of Mathlib. -/

@[expose] public section

namespace Cases

/-- The order of a complete lattice. -/
def Below {α : Type*} [CompleteLattice α] (a b : α) : Prop := a ≤ b

end Cases
