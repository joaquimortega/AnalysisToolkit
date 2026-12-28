module

public import Cases.Base

/-! `open … hiding` of a lemma that is not copied, when another namespace has a copied definition of the same last name. -/

@[expose] public section

namespace Cases

open HidingSame hiding same

theorem hidingSame_main (n : ℕ) : n < height (HidingCopied.same n) := by
  unfold height HidingCopied.same; omega

end Cases
