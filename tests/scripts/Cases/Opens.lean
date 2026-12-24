module

public import Cases.Base

/-! `open` of a namespace, or of lemmas, that are only used in proofs; of a
namespace that has only scoped instances. -/

@[expose] public section

namespace Cases

open Sub
open Cases (unused_pos double)
open Real (sqrt)
open scoped Cases.OnlyScoped

theorem opens_main (n : ℕ) (x : ℝ) : n ≤ double n + 1 ∧ 0 ≤ sqrt x :=
  ⟨(helper n).trans (by unfold double; omega), Real.sqrt_nonneg x⟩

end Cases
