import NewSpider.ZeroBase

/-! # Paying for hidden threes from their positive terms -/
namespace NewSpider.Zero

theorem budget_mono {L z y : ℕ} {a b : ℚ} (hl : 2 ≤ L) (ha : 1 ≤ a) (hab : a ≤ b) :
    budget L z y a ≤ budget L z y b := by
  have hl' : (2:ℚ) ≤ L := by exact_mod_cast hl
  have hp : (0:ℚ) < (L:ℚ)-1 := by linarith
  have hl0 : (0:ℚ) < L := by linarith
  have ha0 : 0 < a := by linarith
  unfold budget
  refine add_le_add (add_le_add le_rfl ?_) ?_
  · apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) hp.le)
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hab (by positivity))) _
  · apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) (mul_nonneg (by norm_num) hp.le))
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hab (by positivity))) _

theorem threshold_mono {L z y h : ℕ} {a b : ℚ} (hl : 2 ≤ L) (ha : 1 ≤ a) (hab : a ≤ b) :
    threshold L z y h a ≤ threshold L z y h b :=
  sub_le_sub (mul_le_mul_of_nonneg_left
    (budget_mono (z := z) (y := y) hl ha hab) (show (0:ℚ) ≤ 2 by norm_num)) le_rfl

theorem discount_nonneg {L z : ℕ} {a : ℚ} (hl : 2 ≤ L) (hz : z < L) (ha : 1 ≤ a) :
    2*(1+(z:ℚ)/((L:ℚ)-1))/(3*L) ≤
      3/((L:ℚ)-1)*(1-3/(2*L*a)) := by
  have hl' : (2:ℚ) ≤ L := by exact_mod_cast hl
  have hz' : (z:ℚ)+1 ≤ L := by exact_mod_cast hz
  have hp : (0:ℚ) < (L:ℚ)-1 := by linarith
  have hl0 : (0:ℚ) < L := by linarith
  have hh : 3/(2*(L:ℚ)*a) ≤ 3/(2*(L:ℚ)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact le_mul_of_one_le_right (by positivity) ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1) (div_nonneg (by norm_num) hp.le))
  have hz₁ : (z:ℚ)/((L:ℚ)-1) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  calc
    _ ≤ 4/(3*(L:ℚ)) := div_le_div_of_nonneg_right (by linarith only [hz₁]) (by positivity)
    _ ≤ (3*(2*(L:ℚ)-3))/(((L:ℚ)-1)*(2*(L:ℚ))) := by
      rw [div_le_div_iff₀ (by positivity) (mul_pos hp (by positivity))]
      have ht := mul_le_mul_of_nonneg_right hl' hl0.le
      linarith only [ht,hl']
    _ = _ := by rw [div_mul_eq_div_div]; field_simp

theorem budget_le_threshold {L z y h : ℕ} {a : ℚ} (hl : 2 ≤ L)
    (hz : z+h ≤ L) (ha : 1 ≤ a) : 2 * budget L z y a ≤ threshold L z (y+h) h a := by
  by_cases hh : h = 0
  · simp [hh,threshold]
  have hd := mul_le_mul_of_nonneg_right
    (discount_nonneg hl (show z < L by omega) ha) (Nat.cast_nonneg (α := ℚ) h)
  refine le_trans (le_add_of_nonneg_right (sub_nonneg.mpr hd)) (le_of_eq ?_)
  unfold threshold budget
  rw [Nat.cast_add]
  simp only [div_mul_eq_div_div]
  ring

end NewSpider.Zero
