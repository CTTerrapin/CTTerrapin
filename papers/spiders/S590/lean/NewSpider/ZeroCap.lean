import NewSpider.OneBounds
import NewSpider.ZeroBudget
import ShortExec.Zero

/-! # Integer threshold for the zero-singleton search -/
namespace NewSpider.ZeroSearch
open G45 OneSearch

theorem count_eq (xs : Blocks) (d : ℕ) : count xs d = (fixed xs).count d := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change (if p.1 = d then p.2 else 0) + count xs d =
      (List.replicate p.2 p.1 ++ fixed xs).count d
    by_cases h : p.1 = d
    · simp [h,ih]
    · simp [h,ih,Ne.symm h,List.count_replicate]

theorem numerator_le (xs : Blocks) (Y : List ℕ) (hx : ∀ a ∈ fixed xs, 2 ≤ a)
    (hy : ∀ a ∈ Y, 2 ≤ a) (hw : (fixed xs ++ Y).sum = 1170) :
    ((lower xs + (Y.length * Y.length * scale) / (1170 - weight xs - Y.length) : ℕ) : ℚ)
      ≤ (scale:ℚ) * ((fixed xs ++ Y).map recip).sum := by
  rw [List.sum_append] at hw
  rw [List.map_append,List.sum_append,mul_add,Nat.cast_add]
  apply add_le_add (fixed_lower xs hx)
  rw [weight_eq,show 1170 - (fixed xs).sum = Y.sum by omega]
  refine (down _ _).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (jensen Y hy) (by positivity)))
  have hl := min_weight 2 Y hy
  rw [Nat.cast_sub (by omega : Y.length ≤ Y.sum),Nat.cast_mul,Nat.cast_mul]
  ring

private theorem real_formula (L z y S T : ℚ) (hl : 2 ≤ L) (_hs : 0 < S) (ht : 0 < T) :
    2*S + 4*z*S*(T-2*S)/((L-1)*T) + 3*y*S*(2*T-3*S)/(2*(L-1)*T) =
      2*S * (1 + 2*z/(L-1)*(1-2/(L*(T/(L*S)))) +
        3*y/(2*(L-1))*(1-3/(2*L*(T/(L*S))))) := by
  have hL : 0 < L := by linarith
  have hL' : 0 < L-1 := by linarith
  field_simp
  ring

theorem floor_le (L z y S T : ℕ) (hl : 2 ≤ L) (hs : 0 < S) (ht : L*S ≤ T) :
    ((2*S + 4*z*S*(T-2*S)/((L-1)*T) + 3*y*S*(2*T-3*S)/(2*(L-1)*T) : ℕ):ℚ) ≤
    2*(S:ℚ) * Zero.budget L z y (T/((L:ℚ)*S)) := by
  have h₂ := (Nat.mul_le_mul_right S hl).trans ht
  have h₃ : 3*S ≤ 2*T := by omega
  have ht' : 0 < T := by omega
  rw [Nat.cast_add,Nat.cast_add]
  refine le_trans (add_le_add (add_le_add le_rfl (down _ _)) (down _ _)) (le_of_eq ?_)
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub h₂,Nat.cast_sub h₃,
    Nat.cast_sub (by omega : 1 ≤ L),Nat.cast_one,Zero.budget]
  exact real_formula _ _ _ _ _ (by exact_mod_cast hl) (by exact_mod_cast hs) (by exact_mod_cast ht')

theorem cap_le (xs : Blocks) (Y : List ℕ) (hx : ∀ a ∈ fixed xs, 2 ≤ a)
    (hy : ∀ a ∈ Y, 2 ≤ a) (hw : (fixed xs ++ Y).sum = 1170)
    (hl : 2 ≤ (fixed xs ++ Y).length) :
    (cap xs Y.length : ℚ) ≤ 2 * (scale:ℚ) *
      Zero.budget (fixed xs ++ Y).length ((fixed xs).count 2)
        ((fixed xs).count 3) (A (fixed xs ++ Y)) := by
  let M := fixed xs ++ Y
  let L := M.length
  let T := L*scale + lower xs + Y.length*Y.length*scale/(1170-weight xs-Y.length)
  have ht : L*scale ≤ T := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hs : 0 < scale := by unfold scale; positivity
  unfold cap
  dsimp only
  rw [width_eq,← List.length_append,twos_eq,count_eq]
  refine (floor_le _ _ _ _ _ hl hs ht).trans ?_
  have hl' : (0:ℚ) < L := by exact_mod_cast (by change 2 ≤ L at hl; omega : 0 < L)
  have hs' : (0:ℚ) < scale := by exact_mod_cast hs
  have hpos := mul_pos hl' hs'
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hs'.le)
  apply Zero.budget_mono hl
  · apply (le_div_iff₀ hpos).mpr
    rw [one_mul]
    exact_mod_cast ht
  · apply (div_le_iff₀ hpos).mpr
    change (T:ℚ) ≤ (1 + (M.map recip).sum / L) * ((L:ℚ)*scale)
    have hterm : (1 + (M.map recip).sum / L) * ((L:ℚ)*scale) =
        (L:ℚ)*scale + (scale:ℚ)*(M.map recip).sum := by
      rw [add_mul,one_mul,← mul_assoc,div_mul_cancel₀ _ hl'.ne',mul_comm (M.map recip).sum]
    rw [hterm]
    unfold T
    rw [Nat.add_assoc,Nat.cast_add,Nat.cast_mul]
    exact add_le_add le_rfl (numerator_le xs Y hx hy hw)

end NewSpider.ZeroSearch
