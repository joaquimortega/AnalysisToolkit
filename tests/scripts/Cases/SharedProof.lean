module

public import Cases.Base

/-! Lean uses the proof inside `first` again in `second`: `first` is copied for that reason, and
with it what `first` needs. -/

@[expose] public section

namespace Cases

/-- Needed only by `first`. -/
def base : ℕ := 5

/-- Not in the statement. -/
def first (n : ℕ) (h : 3 < n) : Fin n × ℕ := (⟨2, by have := h; omega⟩, base)

/-- Contains the same proof as `first`. -/
def second (n : ℕ) (h : 3 < n) : Fin n := ⟨2, by have := h; omega⟩

theorem shared_main (n : ℕ) (h : 3 < n) : (second n h : ℕ) = 2 := rfl

end Cases
