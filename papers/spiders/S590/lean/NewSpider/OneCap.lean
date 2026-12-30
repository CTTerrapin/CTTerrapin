import NewSpider.OneBounds

/-! # Correct rounding of the singleton threshold -/
namespace NewSpider.OneSearch
open G45

theorem high_range (M : List ℕ) :
    0 ≤ (M.map highMark).sum ∧ (M.map highMark).sum ≤ (M.length : ℚ) := by
  induction M with
  | nil => simp
  | cons a M ih =>
    have ha : 0 ≤ highMark a ∧ highMark a ≤ 1 := by
      unfold highMark
      split
      · next h =>
        have hd : (4:ℚ) ≤ a := by exact_mod_cast h
        have hp : 0 < (a:ℚ)-1 := by linarith
        exact ⟨div_nonneg (by norm_num) hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩
      · norm_num
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_comm (M.length:ℚ),List.map_cons,List.sum_cons]
    exact ⟨add_nonneg ha.1 ih.1, add_le_add ha.2 ih.2⟩

theorem bonus_le (M : List ℕ) (hM : ∀ a ∈ M, 2 ≤ a) (hl : 0 < M.length)
    (z V : ℕ) (hz : z ≤ M.count 2) (hv : (V:ℚ) ≤ (scale:ℚ) * (M.map recip).sum) :
    ((z * (V-scale) / ((M.length-1)*M.length) : ℕ) : ℚ) ≤
      (scale:ℚ) * (((M.count 2:ℚ) / M.length) *
         (((M.map recip).sum - 1) / ((M.length:ℚ)-1))) := by
  by_cases h0 : M.count 2 = 0
  · simp [h0,show z = 0 by omega]
  have hm : 1 ≤ (M.map recip).sum := by
    have ha : (1:ℚ) ≤ M.count 2 := by exact_mod_cast (show 1 ≤ M.count 2 by omega)
    have hb : 0 ≤ (M.count 3:ℚ) / 2 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
    rw [S590.One.recip_split M hM]
    exact le_trans ha (le_trans (le_add_of_nonneg_right hb)
      (le_add_of_nonneg_right (high_range M).1))
  have ht : ((V-scale:ℕ):ℚ) ≤ (scale:ℚ) * ((M.map recip).sum-1) := by
    by_cases h : scale ≤ V
    · rw [Nat.cast_sub h,mul_sub,mul_one]
      exact sub_le_sub hv le_rfl
    · rw [Nat.sub_eq_zero_of_le (by omega : V ≤ scale),Nat.cast_zero]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hm)
  refine (down _ _).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hl,Nat.cast_one]
  have hh := mul_le_mul (show (z:ℚ) ≤ M.count 2 by exact_mod_cast hz) ht
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hh' := div_le_div_of_nonneg_right hh
    (mul_nonneg (sub_nonneg.mpr (show (1:ℚ) ≤ M.length by exact_mod_cast hl))
      (show (0:ℚ) ≤ M.length by positivity))
  refine hh'.trans (le_of_eq ?_)
  rw [div_mul_eq_div_div]
  ring

theorem threshold_le (M : List ℕ) (hM : ∀ a ∈ M, 2 ≤ a) (hl : 0 < M.length)
    (z U V : ℕ) (hz : z ≤ M.count 2)
    (hu : (scale:ℚ) * (M.map highMark).sum ≤ (U:ℚ))
    (hv : (V:ℚ) ≤ (scale:ℚ) * (M.map recip).sum) :
    ((scale + z * (V-scale) / ((M.length-1)*M.length) - up U M.length : ℕ) : ℚ)
       ≤ (scale:ℚ) * S590.One.budget M := by
  have hbonus := bonus_le M hM hl z V hz hv
  have hl' : (0:ℚ) < M.length := by exact_mod_cast hl
  have hu' : (scale:ℚ) * ((M.map highMark).sum / M.length) ≤ (up U M.length : ℚ) := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hu hl'.le).trans (Spider6053.roundUp _ _ hl)
  have hh : (M.map highMark).sum / M.length ≤ (1:ℚ) :=
    (div_le_iff₀ hl').mpr (by rw [one_mul]; exact (high_range M).2)
  change _ ≤ (scale:ℚ) * (1 - (M.map highMark).sum / M.length + _)
  rw [mul_add,mul_sub,mul_one]
  by_cases h : up U M.length ≤ scale + z * (V-scale) / ((M.length-1)*M.length)
  · rw [Nat.cast_sub h,Nat.cast_add]
    linarith only [hu',hbonus]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    apply add_nonneg
    · exact sub_nonneg.mpr (by simpa using mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg scale))
    · exact le_trans (Nat.cast_nonneg _) hbonus

theorem cap_le (xs : Blocks) (d : ℕ) (Y : List ℕ) (hd : 2 ≤ d)
    (hx : ∀ a ∈ fixed xs, 2 ≤ a) (hy : ∀ a ∈ Y, d ≤ a)
    (hw : (fixed xs ++ Y).sum = 1169) :
    (cap xs d Y.length:ℚ) ≤ 2 * (scale:ℚ) * S590.One.budget (fixed xs ++ Y) := by
  have hy' := fun a ha => hd.trans (hy a ha)
  have hM : ∀ a ∈ fixed xs ++ Y, 2 ≤ a := by
    intro a ha
    exact (List.mem_append.mp ha).elim (hx a) (hy' a)
  have hl : 0 < (fixed xs ++ Y).length := by
    apply List.length_pos_of_ne_nil
    intro h
    simp [h] at hw
  have hz : twos xs ≤ (fixed xs ++ Y).count 2 := by
    rw [twos_eq,List.count_append]; omega
  have ht := threshold_le _ hM hl _ _ _ hz (whole_upper xs d Y hy) (whole_lower xs Y hx hy' hw)
  unfold cap
  dsimp only
  rw [width_eq,← List.length_append,Nat.cast_mul,Nat.cast_ofNat,mul_assoc (2:ℚ) (scale:ℚ)]
  exact mul_le_mul_of_nonneg_left ht (show (0:ℚ) ≤ 2 by norm_num)

end NewSpider.OneSearch
