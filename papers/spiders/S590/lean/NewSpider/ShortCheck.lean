import NewSpider.Short
import NewSpider.FullSound
import ShortExec.ShortCheck

/-! # Soundness of the short parity computation with a fallback -/
namespace NewSpider.Scores
open G45 DP

/-- The fallback only needs to control the score for an actual odd count.
It uses full rows at scale S, while the half test uses rows at scale 2 S. -/
def GridSound (fallback : Fallback) : Prop :=
  ∀ (R : Full.Reward) (M : List ℕ) (σ : ℕ → ℕ) (cap : ℕ) (f : List ℕ → List ℕ → ℚ),
    (∀ U V, (U++V).Perm M → f U V ≤ (DP.get (R U.length) (DP.ex σ U) : ℚ)) →
    fallback Nat.choose R M.length (DP.ex σ M) cap (Full.bits σ M) = true →
    mass M f ≤ (cap : ℚ)

variable {xs : Blocks} {Y : List ℕ} {p : Params} {fallback : Fallback}

theorem Node.half_row (n : Node xs Y p) (U V : List ℕ) (hy : (U++V).Perm Y) :
    half p.m U.length (2*scale*score (fixed xs) Y p.single p.d U V) ≤
      (DP.get (halfRow p (picks Nat.choose 593 xs) U.length) (ex (shift p) U) : ℚ) := by
  by_cases hh : 2*U.length > p.m
  · simp only [half,if_neg (by omega : ¬ 2*U.length < p.m),
      if_neg (by omega : 2*U.length ≠ p.m)]
    exact Nat.cast_nonneg _
  rw [halfRow,if_neg hh]
  have h := n.row U V hy (Array.replicate (p.E+1) 0) Array.size_replicate
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans h

theorem Node.short (n : Node xs Y p) (hgrid : GridSound fallback) {cap : ℕ}
    (ht : Short.verify Nat.choose (halfRow p (picks Nat.choose 593 xs)) (first p) p.m p.E
      (2*cap) (fallback Nat.choose (fullRow p (picks Nat.choose 593 xs))
        p.m p.E cap) = true) :
    (scale : ℚ) * splitMass (fixed xs) Y (fee p.single p.d) ≤ (cap:ℚ) := by
  have hs := Short.verify_sound (shift p) Y n.hm.symm n.he
    (fun U V => 2 * (scale : ℚ) * score (fixed xs) Y p.single p.d U V)
    (fun U V hy => congrArg (2 * (scale : ℚ) * ·) (score_symm _ _ _ _ n.hw _ _ hy))
    (fun U V hy he => mul_eq_zero_of_right _ (n.early _ _ hy he))
    (fun U V hy _ => n.half_row U V hy) ht
  have h₂ : (0:ℚ) < 2 := by norm_num
  rw [mass_score,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at hs
  apply (mul_le_mul_iff_of_pos_left h₂).mp
  apply hs
  intro hfb
  have h := hgrid (fullRow p (picks Nat.choose 593 xs)) Y (shift p) cap
    (fun U V => (scale:ℚ) * score (fixed xs) Y p.single p.d U V) n.all_row
    (by rw [← n.hm,n.he];exact hfb)
  rw [mass_score] at h
  exact mul_le_mul_of_nonneg_left h h₂.le

theorem sTest_sound (hgrid : GridSound fallback) :
    ZeroSearch.Sound (fun _par => sTest choose fallback) := by
  rw [choose_eq]
  intro par jump xs d m Y hd hs _ hm dx hw hl hx h
  have hy : ∀ x ∈ Y, d ≤ x := by
    intro x h'
    obtain ⟨u,rfl⟩ := dx _ h'
    omega
  have hc := ZeroSearch.cap_le xs Y hx (fun x h' => le_trans (by omega) (hy x h')) hw hl
  rw [hm] at hc
  have hS : (0:ℚ) < scale := by exact_mod_cast scale_pos
  have hM : ∀ x ∈ fixed xs ++ Y, 2 ≤ x := by
    intro x h'
    exact (List.mem_append.mp h').elim (hx x) (fun h'' => by have := hy _ h''; omega)
  apply Zero.nonneg_mark d (fixed xs) Y hd hx hy hw hl
    (A (fixed xs ++ Y)) (Zero.mean_bounds _ hM).1 le_rfl
  rw [← fee_zero]
  apply (mul_le_mul_iff_of_pos_left hS).mp
  have n := make_node (s := false) (xs := xs) (by omega : 0 < d) hs hm hw dx
  refine (n.short (cap := ZeroSearch.cap xs m) hgrid h).trans ?_
  rw [← mul_assoc,mul_comm (scale:ℚ) 2]
  exact hc

end NewSpider.Scores
