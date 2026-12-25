import Mathlib

/-! Definitions in a file that is not a `module`, where everything is public and exposed. The
challenge file is a `module`, and its part for this file has to say it. -/

namespace Cases

noncomputable section

/-- Used by the next definition. -/
def bound (n : ℕ) : ℕ := n + 2

/-- Without a proof inside: the names of such proofs are others in a file that is not a `module`. -/
def twice (n : ℕ) : ℕ := 2 * bound n

end

theorem nonModule_main (n : ℕ) : twice n = 2 * (n + 2) := rfl

end Cases
