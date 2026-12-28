module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic

/-! It does not import a `simp` lemma of Mathlib that the proofs inside a definition would use. -/

@[expose] public section

namespace Cases

/-- Real and imaginary parts, as a linear map: `Real.ringHom_apply` proves `map_smul'` in another way. -/
noncomputable def reIm (ι : Type*) : (ι → ℂ) →ₗ[ℝ] (ι ⊕ ι → ℝ) where
  toFun z := Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im)
  map_add' z w := by ext j; cases j <;> simp
  map_smul' r z := by ext j; cases j <;> simp

end Cases
