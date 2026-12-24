module

public import Cases.Base

/-! `variable … in` and `omit … in` before a declaration, also in several lines. -/

@[expose] public section

namespace Cases

variable {α : Type*} [AddCommMonoid α] [DecidableEq α]

variable (α) in
/-- The type is an explicit argument only here. -/
def zeroOf : α := 0

omit [DecidableEq α]
  [AddCommMonoid α] in
theorem scoped_omit (a : α) : a = a := rfl

theorem scoped_main : zeroOf α + zeroOf α = zeroOf α := add_zero _

end Cases
