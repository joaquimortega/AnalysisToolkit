module

public import Cases.Base

/-! The same local notation, with a docstring, in two files of which definitions are copied. -/

@[expose] public section

namespace Cases

/-- The notation of `Cases/Base.lean`. -/
local notation "δ" => double

/-- Uses it. -/
def octuple (n : ℕ) : ℕ := δ (quadruple n)

theorem notation_main (n : ℕ) : octuple n = δ (δ (δ n)) := rfl

end Cases
