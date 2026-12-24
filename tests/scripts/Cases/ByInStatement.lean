module

public import Cases.Base

/-! A proof by tactics inside a statement, used again in another statement. The proofs of the main
theorems are not copied, and neither is what they use. -/

@[expose] public section

namespace Cases

/-- A number below a positive one. -/
def under (n : ℕ) (_ : 0 < n) : ℕ := n - 1

theorem by_first (n : ℕ) (hn : 2 < n) : under n (by have := hn; omega) < n + unused 0 := by
  unfold under; omega

theorem by_second (n : ℕ) (hn : 2 < n) : under n (by have := hn; omega) ≤ n := by
  unfold under; omega

end Cases
