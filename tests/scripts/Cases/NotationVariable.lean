module

public import Cases.Base

/-! A local notation with a variable `V`, when the library has a declaration `Other.V` that is not copied. -/

@[expose] public section

namespace Cases

/-- It has the name of the variable of the notation; nothing in the statement uses it. -/
def Other.V : ℕ := 3

/-- The double of the successor. -/
local notation "σ" V => double (V + 1)

/-- Uses it. -/
def doubleSucc (n : ℕ) : ℕ := σ n

theorem notationVariable_main (n : ℕ) : doubleSucc n = (σ n) := rfl

theorem V_eq : Other.V = 3 := rfl

end Cases
