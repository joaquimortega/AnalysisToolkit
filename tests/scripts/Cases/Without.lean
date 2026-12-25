module

public import Mathlib
public import Cases.PartOfMathlib

/-! A definition with instances that are others in the challenge file. Key `without`. -/

@[expose] public section

namespace Cases

theorem without_main {α : Type*} [CompleteLattice α] (a : α) : Below a a := le_refl a

end Cases
