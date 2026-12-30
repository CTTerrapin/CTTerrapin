import NewSpider.Mark
import NewSpider.ZeroMain
import NewSpider.ZeroBudget

/-! # Using upper integer marks in the no-singleton check -/
namespace NewSpider.Zero
open G45 NewSpider.Scores

theorem high_cover {a d : ℕ} (hd : 2 ≤ d) (ha : d ≤ a) :
    (scale:ℚ) * recip a ≤ (Scores.high d:ℚ) := by
  rw [recip,← mul_div_assoc,mul_one]
  refine le_trans ?_ (ceil_correct scale (d-1) (by omega))
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast (show 0 < d-1 by omega))
  rw [Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one]
  exact sub_le_sub (by exact_mod_cast ha) le_rfl

theorem fixed_upper (I : List ℕ) (hI : ∀ x ∈ I, 2 ≤ x) :
    (scale:ℚ) * (I.map recip).sum ≤ ((I.map Scores.high).sum : ℚ) := by
  induction I with
  | nil => simp
  | cons a I ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    exact add_le_add (high_cover (hI _ List.mem_cons_self) le_rfl)
      (ih (fun x hx => hI x (List.mem_cons_of_mem _ hx)))

theorem hidden_upper (d : ℕ) (U : List ℕ) (hd : 3 ≤ d) (hU : ∀ x ∈ U, d ≤ x) :
    (scale:ℚ) * ((U.map recip).sum - (U.count 3 : ℚ)/6) ≤
      (U.length:ℚ) * (Scores.high (max 4 d):ℚ) := by
  induction U with
  | nil => simp
  | cons a U ih =>
    have ha := hU a List.mem_cons_self
    specialize ih (fun x hx => hU x (List.mem_cons_of_mem _ hx))
    rw [List.map_cons,List.sum_cons,List.count_cons,List.length_cons,Nat.cast_add (U.length) 1,Nat.cast_one]
    by_cases he : a = 3
    · subst a
      rw [if_pos (by decide),Nat.cast_add,Nat.cast_one]
      rw [show d = 3 by omega,show max 4 3 = 4 by decide] at ih ⊢
      have hh := high_cover (show 2 ≤ 4 by decide) (le_refl 4)
      rw [show recip 3 = recip 4 + 1/6 by norm_num [recip]]
      linarith only [ih,hh]
    · have hh := high_cover (show 2 ≤ max 4 d by omega) (show max 4 d ≤ a by omega)
      simp only [beq_iff_eq,he,if_false,add_zero]
      linarith only [ih,hh]

theorem mark_ge (d : ℕ) (I U : List ℕ) (hd : 3 ≤ d)
    (hI : ∀ x ∈ I, 2 ≤ x) (hU : ∀ x ∈ U, d ≤ x) :
    capped I U ≤ Scores.mark d I U := by
  unfold Scores.mark
  split
  · next hz =>
    have hi : I = [] := List.length_eq_zero_iff.mp (by omega)
    have hu : U = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hi,hu,capped,A]
  · next hn =>
    have hl : (0:ℚ) < (I.length:ℚ)+U.length :=
      by exact_mod_cast (show 0 < I.length+U.length by omega)
    have hq : (0:ℚ) < scale := by exact_mod_cast Scores.scale_pos
    have he := add_le_add (fixed_upper I hI) (hidden_upper d U hd hU)
    simp only [capped,A,List.map_append,List.sum_append,List.length_append,Nat.cast_add,Nat.cast_mul]
    rw [le_div_iff₀ (mul_pos hl hq)]
    calc
      _ = ((I.length:ℚ)+U.length) * scale +
          ((scale:ℚ) * (I.map recip).sum + scale * ((U.map recip).sum - (U.count 3:ℚ)/6)) := by
        field_simp
        ring
      _ ≤ _ := add_le_add le_rfl he

theorem mark_all (d : ℕ) (X Y : List ℕ) (hd : 3 ≤ d)
    (hX : ∀ x ∈ X, 2 ≤ x) (hY : ∀ x ∈ Y, d ≤ x)
    (I J U V : List ℕ) (hx : (I,J) ∈ cuts X) (hy : (U,V) ∈ cuts Y) :
    capped I U ≤ Scores.mark d I U ∧ capped J V ≤ Scores.mark d J V := by
  have hx' : (I++J).Perm X := cuts_perm hx
  have hy' : (U++V).Perm Y := cuts_perm hy
  exact ⟨mark_ge d _ _ hd
      (fun x h => hX x (hx'.mem_iff.mp (List.mem_append.mpr (.inl h))))
      (fun x h => hY x (hy'.mem_iff.mp (List.mem_append.mpr (.inl h)))),
    mark_ge d _ _ hd
      (fun x h => hX x (hx'.mem_iff.mp (List.mem_append.mpr (.inr h))))
      (fun x h => hY x (hy'.mem_iff.mp (List.mem_append.mpr (.inr h))))⟩

theorem nonneg_mark (d : ℕ) (X Y : List ℕ) (hd : 3 ≤ d)
    (hX : ∀ x ∈ X, 2 ≤ x) (hY : ∀ x ∈ Y, d ≤ x)
    (hw : (X++Y).sum = 1170) (hl : 2 ≤ (X++Y).length)
    (a₀ : ℚ) (hlow : 1 ≤ a₀) (hA : a₀ ≤ A (X++Y))
    (hscore : splitMass X Y (charge (Scores.mark d)) ≤
       2 * budget (X++Y).length (X.count 2) (X.count 3) a₀) :
    0 ≤ balance (X++Y) := by
  have hs : ∀ a ∈ X++Y, 2 ≤ a := by
    intro a ha
    exact (List.mem_append.mp ha).elim (hX a) (fun h => by have := hY a h; omega)
  apply nonneg_capped X Y hs hw hl _ (mark_all d X Y hd hX hY)
  refine hscore.trans (le_trans ?_ (threshold_mono hl hlow hA))
  have hz : Y.count 2 = 0 := List.count_eq_zero.mpr (fun h => by have := hY _ h; omega)
  rw [List.count_append,List.count_append,hz,add_zero]
  apply budget_le_threshold hl _ hlow
  rw [List.length_append]
  exact Nat.add_le_add List.count_le_length List.count_le_length

end NewSpider.Zero
