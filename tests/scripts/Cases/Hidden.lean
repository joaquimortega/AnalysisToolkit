module

public import Cases.HiddenBody

/-! The height of a definition that uses one whose body is not exposed: key `hidden`. Neither body
is exposed, so in a single file the second would see the first one. -/

public section

namespace Cases

/-- Its height counts `hiddenBody` as a constant without a body. -/
def usesHidden (n : ℕ) : ℕ := hiddenBody n

theorem hidden_main (n : ℕ) : usesHidden n = n + 3 := by
  rw [usesHidden, hiddenBody_eq]

end Cases
