import ShortExec.HalfLong
import NewSpider.ShortCheck
import NewSpider.LongSound

/-!
# The middle-level parity estimate with a hidden-three allowance

At the actual parity count q the total excess E determines the number B of
two-unit increments. Hence a successful comparison with a q-dependent limit
is an instance of the hypergeometric estimate with that fixed limit. The
remaining q values are irrelevant for this particular multiset.
-/
namespace NewSpider.Scores
open G45 DP

private theorem specializeLimit {C : Comb} {R : Full.Reward} {start m E : ℕ}
    {limit : ℕ → ℕ → ℕ} (h : variableLimit C R start m E limit = true)
    (q B : ℕ) (he : q+2*B = E) :
    Short.verify C R start m E (limit q B) (fun j => j != q) = true := by
  unfold variableLimit at h
  unfold Short.verify
  simp only [List.all_eq_true, Bool.or_eq_true] at h ⊢
  intro j hj
  by_cases eq : j = q
  · subst j
    have eqB : (E-q)/2 = B := by omega
    specialize h q hj
    rw [eqB] at h ⊢
    exact Or.inl h
  · exact Or.inr (bne_iff_ne.mpr eq)

private theorem Node.midBonus {xs : Blocks} {Y : List ℕ} {p : Params} {cap : ℕ}
    (n : Node xs Y p) (hd : p.d = 3)
    (h : variableLimit Nat.choose (halfRow p (picks Nat.choose 593 xs)) (first p)
      p.m p.E (fun q B => 2*(cap + bonus p.L (OneSearch.twos xs) (p.m-q-B))) = true) :
    (scale : ℚ) * splitMass (fixed xs) Y (fee p.single p.d) ≤
      (cap:ℚ) + bonus (fixed xs ++ Y).length ((fixed xs).count 2) (Y.count 3) := by
  have ht := specializeLimit h (Full.bits (shift p) Y) (Full.units (shift p) Y)
    ((Full.split_ex _ _).trans n.he)
  have hs := Short.verify_sound (shift p) Y n.hm.symm n.he
    (fun U V => 2 * (scale : ℚ) * score (fixed xs) Y p.single p.d U V)
    (fun U V hy => congrArg (2 * (scale : ℚ) * ·) (score_symm _ _ _ _ n.hw _ _ hy))
    (fun U V hy he => mul_eq_zero_of_right _ (n.early _ _ hy he))
    (fun U V hy _ => n.half_row U V hy) ht (by simp [Full.bits])
  rw [mass_score, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at hs
  refine ((mul_le_mul_iff_of_pos_left (by norm_num : (0:ℚ) < 2)).mp hs).trans ?_
  rw [Nat.cast_add, OneSearch.twos_eq, n.hl, List.length_append, n.hm]
  apply add_le_add_left
  apply Nat.cast_le.mpr
  apply Zero.bonus_mono
  apply count_threes
  intro x hx hz
  obtain ⟨u,rfl⟩ := n.dx x hx
  rw [shift, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ n.hs] at hz
  rw [hz,mul_zero,add_zero,hd]

theorem fastLong_sound : ZeroSearch.Sound (fastLong choose) := by
  intro par jump xs d m Y hd hs hj hm dx hw hl hx h
  rw [fastLong, Bool.or_eq_true] at h
  rcases h with h|h
  · simp only [Bool.and_eq_true, beq_iff_eq, choose_eq] at h
    obtain ⟨⟨_,rfl⟩, hgood⟩ := h
    have hy : ∀ x ∈ Y, 3 ≤ x := by
      intro x h'
      obtain ⟨u,rfl⟩ := dx _ h'
      omega
    have hc := ZeroSearch.cap_le xs Y hx (fun x h' => le_trans (by omega) (hy x h')) hw hl
    rw [hm] at hc
    have hS : (0:ℚ) < scale := by exact_mod_cast scale_pos
    apply Zero.nonneg_mark_bonus 3 (fixed xs) Y hd hx hy hw hl
    have n := make_node (s := false) (xs := xs) (by omega : 0 < 3) hs hm hw dx
    have ht := n.midBonus (cap := ZeroSearch.cap xs m) rfl hgood
    rw [← fee_zero]
    apply (mul_le_mul_iff_of_pos_left hS).mp
    rw [mul_add,mul_div_cancel₀ _ hS.ne']
    refine ht.trans (add_le_add_right ?_ _)
    rw [← mul_assoc,mul_comm (scale:ℚ) 2]
    exact hc
  · exact enhanced_sound par jump xs d m Y hd hs hj hm dx hw hl hx h

end NewSpider.Scores
