module

public import Cases.Base

/-! `include` in a line of its own: without it the statement loses the hypothesis, and is false. -/

@[expose] public section

namespace Cases

variable {n : ℕ} (hn : double n = 0)

include hn in
theorem include_in : n = 0 := by unfold double at hn; omega

section

variable (m : ℕ) (hm : double m = 2)

include hm

theorem include_main : ∃ k, k = 1 ∧ k ≤ 1 :=
  ⟨m, by unfold double at hm; omega, by unfold double at hm; omega⟩

end

end Cases
