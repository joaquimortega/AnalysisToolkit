import Mathlib
import Cases.PartOfMathlibPlain

/-! The key `without` for a file that is not a `module`: the two repairs change the same line. -/

namespace Cases

theorem withoutPlain_main {α : Type*} [CompleteLattice α] (a : α) : BelowPlain a a := le_refl a

end Cases
