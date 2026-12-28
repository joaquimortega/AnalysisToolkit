module

public import Cases.Base

/-! `open … hiding` of a lemma that is not copied: nothing is left to hide, but the statement needs the namespace. -/

@[expose] public section

namespace Cases

open HidingNothing hiding lost

theorem hidingNothing_main (n : ℕ) : n < width n := HidingNothing.lost n

end Cases
