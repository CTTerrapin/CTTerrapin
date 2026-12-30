import NewSpider.Rows

namespace NewSpider.Scores

/-- All marks at a node are upper bounds, except that unexposed threes
are charged as fours. Their correction is accounted for separately. -/
def mark (d : ℕ) (I U : List ℕ) : ℚ :=
  if I.length + U.length = 0 then 1 else
  (((I.length+U.length)*scale + ((I.map high).sum + U.length*high (max 4 d)) : ℕ) : ℚ) /
    (((I.length+U.length)*scale : ℕ) : ℚ)

theorem scale_pos : 0 < scale := by decide

theorem ceil_correct (a b : ℕ) (hb : 0 < b) :
    (a:ℚ) / b ≤ (ceilDiv a b : ℚ) := by
  rw [div_le_iff₀ (by positivity)]
  suffices a ≤ ceilDiv a b * b by exact_mod_cast this
  have ht := Nat.mod_add_div (a+b-1) b
  have := Nat.mod_lt (a+b-1) hb
  rw [ceilDiv,mul_comm]
  omega

end NewSpider.Scores
