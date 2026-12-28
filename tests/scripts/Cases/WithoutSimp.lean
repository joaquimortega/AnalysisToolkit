module

public import Mathlib
public import Cases.PartOfMathlibSimp

/-! A definition whose proofs use another `simp` lemma in the challenge file. An entry `simp NAME` of the key
`without`. -/

@[expose] public section

namespace Cases

theorem withoutSimp_main {ι : Type*} (z : ι → ℂ) (i : ι) : reIm ι z (.inl i) = (z i).re := rfl

end Cases
