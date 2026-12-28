module

public import Mathlib

/-! Definitions and lemmas that the other cases use from another file. -/

@[expose] public section

namespace Cases

/-- A definition that is not needed by any statement. -/
def unused (n : ℕ) : ℕ := n + 1

theorem unused_pos (n : ℕ) : 0 < unused n := Nat.succ_pos n

namespace Sub

theorem helper (n : ℕ) : n ≤ n + 1 := Nat.le_succ n

end Sub

namespace OnlyScoped

attribute [scoped instance] Classical.propDecidable

end OnlyScoped

/-! Four namespaces for `open … hiding`: names on two lines, nothing left to hide, the same last name in two
namespaces, and `open … hiding … in`. -/

namespace HidingLines

/-- A definition with a long name, so that the names to hide need two lines. -/
def firstNumber (n : ℕ) : ℕ := n + 2

/-- Another name to hide. -/
def secondNumber (n : ℕ) : ℕ := n + 3

/-- The definition that the statement uses. -/
def size (n : ℕ) : ℕ := n + 4

theorem lost (n : ℕ) : n < size n := by unfold size; omega

end HidingLines

namespace HidingNothing

/-- The definition that the statement uses. -/
def width (n : ℕ) : ℕ := n + 5

theorem lost (n : ℕ) : n < width n := by unfold width; omega

end HidingNothing

namespace HidingCopied

/-- It is copied, and has the same last name as a lemma that is not copied. -/
def same (n : ℕ) : ℕ := n + 6

end HidingCopied

namespace HidingSame

/-- The definition that the statement uses. -/
def height (n : ℕ) : ℕ := n + 7

theorem same (n : ℕ) : n < height n := by unfold height; omega

end HidingSame

namespace HidingIn

/-- The definition that the statement uses. -/
def depth (n : ℕ) : ℕ := n + 8

theorem lost (n : ℕ) : n < depth n := by unfold depth; omega

end HidingIn

/-- The doubled number. -/
def double (n : ℕ) : ℕ := 2 * n

/-- A local notation with a docstring, also in another file. -/
local notation "δ" => double

/-- Uses the notation. -/
def quadruple (n : ℕ) : ℕ := δ (δ n)

end Cases
