import NewSpider.Test
import NewSpider.Full
import NewSpider.ZeroTraversal
import NewSpider.ZeroCap
import NewSpider.ZeroBonus

/-! # Parity checking through the entire sequence -/
namespace NewSpider.Scores
open G45 DP

variable {p : Params} {xs : Blocks} {Y : List ℕ}

theorem Node.all_row (n : Node xs Y p) (U V : List ℕ) (hy : (U++V).Perm Y) :
    (scale:ℚ) * score (fixed xs) Y p.single p.d U V ≤
      (DP.get (fullRow p (picks Nat.choose 593 xs) U.length) (ex (shift p) U) : ℚ) := by
  have h := n.total hy 1
  rw [Nat.cast_one,one_mul] at h
  have he := push_all_le n.hs (n.prefix hy).2 U.length 1 (picks Nat.choose 593 xs)
    (Array.replicate (p.E+1) 0) Array.size_replicate
  exact (le_trans h (le_add_of_nonneg_left (by positivity : 0 ≤
    (DP.get (Array.replicate (p.E+1) 0) (ex (shift p) U) : ℚ)))).trans he

theorem count_threes (σ : ℕ → ℕ) (M : List ℕ) (h : ∀ x ∈ M, σ x = 0 → x=3) :
    M.length - ex (fun x => σ x%2) M - ex (fun x => σ x/2) M ≤ M.count 3 := by
  induction M with
  | nil => simp [ex]
  | cons x M ih =>
    specialize ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    have he := h x List.mem_cons_self
    simp only [List.length_cons,ex,List.map_cons,List.sum_cons,List.count_cons] at ih ⊢
    by_cases hh : x = 3
    · simp [hh] at *; omega
    · have ha : σ x ≠ 0 := fun h0 => hh (he h0)
      simp [hh]; omega

theorem Node.parity {cap : ℕ} (n : Node xs Y p)
    (_hd : 3 ≤ p.d)
    (h : Full.verify (fullRow p (picks Nat.choose 593 xs)) (first p) p.m p.E
      (fun e t => cap + if p.d = 3 then bonus p.L (OneSearch.twos xs) (p.m-e-t) else 0) = true) :
    (scale:ℚ) * splitMass (fixed xs) Y (fee p.single p.d) ≤
      (cap:ℚ) + bonus (fixed xs ++ Y).length ((fixed xs).count 2) (Y.count 3) := by
  have ht := Full.verify_sound (shift p) Y n.hm.symm n.he
    (fun U V => (scale:ℚ) * score (fixed xs) Y p.single p.d U V)
    (fun U V hy he => mul_eq_zero_of_right _ (n.early U V hy he))
    (fun U V hy _ => n.all_row U V hy) h
  rw [mass_score] at ht
  refine ht.trans ?_
  rw [Nat.cast_add,OneSearch.twos_eq,n.hl,List.length_append]
  apply add_le_add_left
  apply Nat.cast_le.mpr
  split
  · next he =>
    rw [n.hm]
    apply Zero.bonus_mono
    apply count_threes
    intro x hx hz
    obtain ⟨u,rfl⟩ := n.dx x hx
    rw [shift,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ n.hs] at hz
    rw [hz,mul_zero,add_zero,he]
  · exact Nat.zero_le _

theorem testZero_sound : ZeroSearch.Sound (testZero choose) := by
  rw [choose_eq]
  intro par jump xs d m Y hd hs _ hm dx hw hl hx h
  have hy : ∀ x ∈ Y, d ≤ x := by
    intro x h'
    obtain ⟨u,rfl⟩ := dx _ h'
    omega
  have hc := ZeroSearch.cap_le xs Y hx (fun x h' => le_trans (by omega) (hy x h')) hw hl
  rw [hm] at hc
  have hS : (0:ℚ) < scale := by exact_mod_cast scale_pos
  apply Zero.nonneg_mark_bonus d (fixed xs) Y hd hx hy hw hl
  rw [testZero] at h
  have ht : (scale : ℚ) * splitMass (fixed xs) Y (Zero.charge (mark d)) ≤
      (ZeroSearch.cap xs m:ℚ) + bonus (fixed xs ++ Y).length ((fixed xs).count 2) (Y.count 3) := by
    rw [← fee_zero]
    split at h
    · have n := make_node (s := false) (xs := xs) (by omega : 0 < d) hs hm hw dx
      exact n.parity hd h
    · exact le_trans (test_sound (s := false) (by omega) hs hm hw dx h)
        (le_add_of_nonneg_right (by positivity))
  apply (mul_le_mul_iff_of_pos_left hS).mp
  rw [mul_add,mul_div_cancel₀ _ hS.ne']
  refine ht.trans (add_le_add_right ?_ _)
  rw [← mul_assoc,mul_comm (scale:ℚ) 2]
  exact hc

end NewSpider.Scores
