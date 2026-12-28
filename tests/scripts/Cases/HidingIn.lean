module

public import Cases.Base

/-! `open … hiding … in` for one theorem, with nothing left to hide. -/

@[expose] public section

namespace Cases

open HidingIn hiding lost in
theorem hidingIn_main (n : ℕ) : n < depth n := HidingIn.lost n

end Cases
