module

public import Cases.Base

/-! A private local instance that only the proofs use. -/

@[expose] public section

namespace Cases

private theorem nonempty_aux : Nonempty (Fin (double 1)) := ⟨⟨0, by decide⟩⟩

attribute [local instance] nonempty_aux

theorem localInstance_main : ∃ _ : Fin (double 1), True := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Fin (double 1)))
  exact ⟨x, trivial⟩

end Cases
