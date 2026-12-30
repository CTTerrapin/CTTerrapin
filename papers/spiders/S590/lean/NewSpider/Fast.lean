import NewSpider.Assembly
import NewSpider.ShortRun

namespace NewSpider.ZeroSearch
open OneSearch
variable {test : Test} {xs : Blocks} {d m : ℕ} {Y : List ℕ}

theorem scanFast_sound (hs : Sound test) (h : Node xs d m Y)
    (child : Blocks → Nat → Nat → Bool)
    (hc : ∀ {ys e n Z}, Node ys e n Z → child ys e n = true → 0 ≤ balance (fixed ys ++ Z))
    (t : ℕ) (Z : List ℕ) (hp : Y.Perm (List.replicate t d ++ Z)) (hz : ∀ a ∈ Z, d+1 ≤ a)
    (n k : ℕ) (hk : k ≤ t) (hu : t < k+n)
    (ht : scanFast test child xs d m n k = true) : 0 ≤ balance (fixed xs ++ Y) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [scanFast] at ht
    rcases (Bool.or_eq_true _ _).mp ht with early|next
    · have he := ((Bool.and_eq_true _ _).mp early).2
      let U := List.replicate (t-k) d ++ Z
      have hU : Y.Perm (List.replicate k d ++ U) := by
        unfold U
        rw [← List.append_assoc,← List.replicate_add,Nat.add_sub_of_le hk]
        exact hp
      have hlow : ∀ a ∈ U, d ≤ a := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · rw [(List.mem_replicate.mp ha).2]
        · exact Nat.le_of_succ_le (hz a ha)
      rw [balance_perm (block_perm hU)]
      exact plain hs (h.takeBlock hU h.gap hlow) he
    obtain ⟨hstep,hrest⟩ := (Bool.and_eq_true _ _).mp next
    by_cases hkt : k = t
    · subst k
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hstep
      rcases hstep with ⟨he,hne⟩|hstep
      · have hl := hp.length_eq
        rw [h.len,List.length_append,List.length_replicate] at hl
        have hw := h.split_weight hp
        rw [List.length_eq_zero_iff.mp (show Z.length = 0 by omega),List.sum_nil] at hw
        omega
      rw [balance_perm (block_perm hp)]
      exact hc (h.takeBlock hp (Nat.le.step h.gap) hz) hstep
    exact ih (k+1) (by omega) (by omega) hrest

theorem visitFast_sound (hs : Sound test) (fuel : ℕ) (h : Node xs d m Y)
    (ht : visitFast test fuel xs d m = true) : 0 ≤ balance (fixed xs ++ Y) := by
  induction fuel generalizing xs d m Y with
  | zero => simp [visitFast] at ht
  | succ fuel ih =>
    rw [visitFast] at ht
    simp only [Bool.or_eq_true,Bool.and_eq_true] at ht
    rcases ht with (ha | ⟨_,hb⟩) | ⟨_,hc|ht⟩
    · exact plain hs h ha
    · exact plain hs h hb
    · exact shortcuts_sound hs h hc
    obtain ⟨t,Z,hp,hz⟩ := split_low d Y h.low
    have he := hp.length_eq
    rw [h.len,List.length_append,List.length_replicate] at he
    have hsum := h.split_weight hp
    have hmin := min_weight _ _ hz
    have heq : (d+1)*m = d*t + t + (d+1)*Z.length := by rw [he]; ring
    let lo := (d+1)*m - (1170-weight xs)
    have hlo : lo ≤ t := by unfold lo; omega
    exact scanFast_sound hs h _ (fun h ht => ih h ht) t Z hp hz (m+1-lo) lo hlo (by omega) ht

theorem byPairFast_sound (hs : Sound test) (M : List ℕ) (hM : ∀ a ∈ M, 2 ≤ a)
    (hw : M.sum = 1170) (hl : 2 ≤ M.length)
    (ht : byPairFast test M.length (M.count 2) = true) : 0 ≤ balance M := by
  obtain ⟨Y,hp,hy⟩ := split_twos M hM
  have he := hp.length_eq
  rw [insert_eq,List.length_append,List.length_append,List.length_replicate,
      show fixed [] = [] by rfl,List.length_nil] at he
  rw [balance_perm hp]
  refine visitFast_sound hs 592 (xs:=insertBlock 2 (M.count 2) []) (m:=M.length-M.count 2)
    (d:=3) ⟨le_rfl,by omega,hy,hp.sum_eq.symm.trans hw,hl.trans_eq hp.length_eq,?_⟩ ht
  intro a ha
  exact hM _ (hp.mem_iff.mpr (List.mem_append.mpr (.inl ha)))

end NewSpider.ZeroSearch

namespace NewSpider.Scores
open G45 DP
theorem lengthFast_sound {test : ZeroSearch.Test} (hs : ZeroSearch.Sound test)
    (M : List ℕ) (hM : ∀ d ∈ M, 2 ≤ d) (hw : M.sum = 1170) (hl : 2 ≤ M.length)
    (hc : lengthCheckFast test M.length = true) : 0 ≤ balance M := by
  obtain ⟨Y,hp,hy⟩ := ZeroSearch.split_twos M hM
  rw [OneSearch.insert_eq,show fixed [] = [] by rfl,List.append_nil] at hp
  have hu := OneSearch.min_weight 3 Y hy
  have hj := hp.sum_eq
  have hk := hp.length_eq
  rw [List.sum_append,List.sum_replicate,nsmul_eq_mul,Nat.cast_id] at hj
  rw [List.length_append,List.length_replicate] at hk
  have hf : feasible M.length (M.count 2) = true := by
    simp only [feasible,Bool.and_eq_true, decide_eq_true_eq,Bool.or_eq_true,
      bne_iff_ne,beq_iff_eq]
    by_cases hem : Y = []
    · simp [hem] at hj hk; omega
    · have := List.length_pos_of_ne_nil hem; omega
  have hv := List.all_eq_true.mp hc (M.count 2) (List.mem_range.mpr (by omega))
  rw [hf] at hv
  exact ZeroSearch.byPairFast_sound hs M hM hw hl hv

end NewSpider.Scores

namespace NewSpider
open G45 Scores

theorem assembleFast {lo hi : ZeroSearch.Test}
    (hlo : ZeroSearch.Sound lo) (hhi : ZeroSearch.Sound hi)
    (h0 : completeRange (lengthCheckFast lo) 2 291 = true)
    (h1 : completeRange (lengthCheck hi) 293 293 = true)
    (hs : OneSearch.block 1 584 = true) :
    Spider.EPositive 590 576 3 := by
  apply from_cuts
  intro r M hM hw
  rcases r with _|(_|r)
  · rw [Nat.add_zero] at hw
    change 0 ≤ balance M
    by_cases h : 2 ≤ M.length
    · have ht := OneSearch.min_weight 2 M hM
      by_cases hl : M.length < 293
      · exact lengthFast_sound hlo M hM hw h (in_range h0 h hl)
      · exact length_sound hhi M hM hw h (in_range h1 (by omega) (by omega))
    · exact Zero.length_one M hw (by omega)
  · have hw' : M.sum = 1169 := by omega
    exact S590.One.nonneg M hM hw' (OneSearch.run_sound single_sound hs M hM hw')
  · let q := List.replicate (r+2) 1 ++ M
    have ht : cut 577 q + cut 578 q + cut 579 q ≤
        pathD q + cut 1 q + cut 2 q + cut 3 q := two_units _ (by omega) M hM 576
    change 0 ≤ balance q
    rw [balance]
    linarith only [ht]

end NewSpider
