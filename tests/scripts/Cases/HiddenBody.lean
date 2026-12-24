module

public import Mathlib

/-! A definition whose body is not exposed. -/

public section

namespace Cases

/-- Its body is not visible in other files. -/
def hiddenBody (n : ℕ) : ℕ := Nat.succ (Nat.succ n) + 1

theorem hiddenBody_eq (n : ℕ) : hiddenBody n = n + 3 := by rfl

end Cases
