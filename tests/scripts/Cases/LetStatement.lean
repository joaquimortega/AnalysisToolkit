module

public import Cases.Base

/-! Statements with `letI … :=` and `have … :=`, and a line that begins with an absolute value. -/

@[expose] public section

namespace Cases

theorem let_main (n : ℕ) :
    letI k := double n
    k = 2 * n := rfl

theorem let_bars (x : ℝ) :
    haveI := x
    0 ≤
      |x| := abs_nonneg x

end Cases
