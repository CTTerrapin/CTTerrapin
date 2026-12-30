import NewSpider.ZeroMark
import ShortExec.CheckZero

/-!
# Integer lower bound for the hidden-three allowance

For L ≥ 3 the excess per hidden three is at least
(14 L − 23 − 4 z) / (6 L (L−1)). Rounding downward and dropping
any unused hidden threes preserves the bound.
-/
namespace NewSpider.Zero
open G45 NewSpider.Scores

theorem bonus_mono {L z r s : ℕ} (h : r ≤ s) : bonus L z r ≤ bonus L z s := by
  unfold bonus
  split
  · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  · exact le_rfl

theorem bonus_le {L z r : ℕ} {a : ℚ} (hl : 3 ≤ L) (hz : z ≤ L) (ha : 1 ≤ a) :
    (bonus L z r:ℚ) / scale ≤
      (3/((L:ℚ)-1)*(1-3/(2*L*a)) - 2*(1+(z:ℚ)/((L:ℚ)-1))/(3*L))*r := by
  have hl' : (3:ℚ) ≤ L := by exact_mod_cast hl
  have hl0 : (0:ℚ) < L := by linarith
  have hp : (0:ℚ) < (L:ℚ)-1 := by linarith
  have hq : (0:ℚ) < scale := by exact_mod_cast Scores.scale_pos
  have hh : 3/(2*(L:ℚ)*a) ≤ 3/(2*(L:ℚ)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact le_mul_of_one_le_right (by positivity) ha
  have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub_left hh 1)
    (div_nonneg (show (0:ℚ) ≤ 3 by norm_num) hp.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sub_le_sub h₁ le_rfl) (Nat.cast_nonneg r))
  rw [bonus,if_pos hl]
  have hd : 0 < 6*L*(L-1) := Nat.mul_pos (by omega) (by omega)
  refine le_trans (div_le_div_of_nonneg_right (Spider6053.roundDown _ _ hd) hq.le)
    (le_of_eq ?_)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show 4*z ≤ 14*L-23 by omega),
    Nat.cast_sub (show 23 ≤ 14*L by omega),Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_sub (show 1 ≤ L by omega)]
  norm_num
  simp only [div_mul_eq_div_div]
  field_simp
  ring

theorem budget_bonus_le {L z y h : ℕ} {a : ℚ}
    (hl : 2 ≤ L) (hz : z+h ≤ L) (ha : 1 ≤ a) :
    2 * budget L z y a + (bonus L z h:ℚ)/scale ≤ threshold L z (y+h) h a := by
  by_cases hl3 : 3 ≤ L
  · refine le_trans (add_le_add le_rfl (bonus_le hl3 (show z ≤ L by omega) ha)) (le_of_eq ?_)
    unfold threshold budget
    rw [Nat.cast_add]
    simp only [div_mul_eq_div_div]
    ring
  · rw [bonus,if_neg hl3,Nat.cast_zero,zero_div,add_zero]
    exact budget_le_threshold hl hz ha

theorem nonneg_mark_bonus (d : ℕ) (X Y : List ℕ) (hd : 3 ≤ d)
    (hX : ∀ x ∈ X, 2 ≤ x) (hY : ∀ x ∈ Y, d ≤ x)
    (hw : (X++Y).sum = 1170) (hl : 2 ≤ (X++Y).length)
    (hscore : splitMass X Y (charge (Scores.mark d)) ≤
       2 * budget (X++Y).length (X.count 2) (X.count 3) (A (X++Y)) +
       (bonus (X++Y).length (X.count 2) (Y.count 3):ℚ) / scale) :
    0 ≤ balance (X++Y) := by
  have hs : ∀ a ∈ X++Y, 2 ≤ a := by
    intro a ha
    exact (List.mem_append.mp ha).elim (hX a) (fun h => by have := hY a h; omega)
  apply nonneg_capped X Y hs hw hl _ (mark_all d X Y hd hX hY)
  refine hscore.trans ?_
  have hz : Y.count 2 = 0 := List.count_eq_zero.mpr (fun h => by have := hY _ h; omega)
  rw [List.count_append,List.count_append,hz,add_zero]
  apply budget_bonus_le hl _ (mean_bounds _ hs).1
  rw [List.length_append]
  exact Nat.add_le_add List.count_le_length List.count_le_length

end NewSpider.Zero
