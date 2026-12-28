module

public import Cases.Base

/-! `open … hiding` with the names on two lines; the one of the second line is a lemma that is not copied. -/

@[expose] public section

namespace Cases

open HidingLines hiding firstNumber secondNumber
  lost

theorem hidingLines_main (n : ℕ) :
    n < size (HidingLines.firstNumber (HidingLines.secondNumber n)) := by
  unfold size HidingLines.firstNumber HidingLines.secondNumber; omega

end Cases
