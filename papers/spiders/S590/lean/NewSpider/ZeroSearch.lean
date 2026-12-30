import NewSpider.ZeroExceptions
import NewSpider.OneSearch

/-! # Coverage of all zero-singleton multiplicity classes -/
namespace NewSpider.ZeroSearch
open OneSearch

variable {test : Test} {xs : Blocks} {d m : ℕ} {Y : List ℕ}

theorem block_perm {k : ℕ} {Z : List ℕ} (hp : Y.Perm (List.replicate k d ++ Z)) :
    (fixed xs ++ Y).Perm (fixed (insertBlock d k xs) ++ Z) := by
  rw [insert_eq,List.append_assoc]
  exact (hp.append_left _).trans (List.perm_append_comm_assoc _ _ _)

theorem Node.takeBlock (h : Node xs d m Y) {k e : ℕ} {Z : List ℕ}
    (hp : Y.Perm (List.replicate k d ++ Z)) (he : 3 ≤ e) (hz : ∀ a ∈ Z, e ≤ a) :
    Node (insertBlock d k xs) e (m-k) Z := by
  have hh := block_perm (xs:=xs) hp
  have hl := hp.length_eq
  rw [List.length_append,List.length_replicate,h.len] at hl
  refine ⟨he,by omega,hz,hh.sum_eq.symm.trans h.wt,h.many.trans_eq hh.length_eq,?_⟩
  intro a ha
  rw [insert_eq,List.mem_append] at ha
  rcases ha with ha | ha
  · exact (List.mem_replicate.mp ha).2.symm ▸ le_trans (by decide : 2 ≤ 3) h.gap
  · exact h.known _ ha

theorem Node.split_weight (h : Node xs d m Y) {t : ℕ} {Z : List ℕ}
    (hp : Y.Perm (List.replicate t d ++ Z)) : weight xs + d*t + Z.sum = 1170 := by
  have hsum := h.total
  rw [hp.sum_eq,List.sum_append,List.sum_replicate,smul_eq_mul,Nat.mul_comm t] at hsum
  omega

theorem scan_sound (hs : Sound test) (h : Node xs d m Y)
    (child : Blocks → Nat → Nat → Bool)
    (hc : ∀ {ys e n Z}, Node ys e n Z → child ys e n = true → 0 ≤ balance (fixed ys ++ Z))
    (t : ℕ) (Z : List ℕ) (hp : Y.Perm (List.replicate t d ++ Z)) (hz : ∀ a ∈ Z, d+1 ≤ a)
    (n k : ℕ) (hk : k ≤ t) (hu : t < k+n)
    (ht : scan test child xs d m n k = true) : 0 ≤ balance (fixed xs ++ Y) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [scan] at ht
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

theorem visit_sound (hs : Sound test) (fuel : ℕ) (h : Node xs d m Y)
    (ht : visit test fuel xs d m = true) : 0 ≤ balance (fixed xs ++ Y) := by
  induction fuel generalizing xs d m Y with
  | zero => simp [visit] at ht
  | succ fuel ih =>
    rw [visit] at ht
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
    exact scan_sound hs h _ (fun h ht => ih h ht) t Z hp hz (m+1-lo) lo hlo (by omega) ht

theorem split_twos (M : List ℕ) (hM : ∀ x ∈ M, 2 ≤ x) :
    ∃ Y, M.Perm (fixed (insertBlock 2 (M.count 2) []) ++ Y) ∧ ∀ a ∈ Y, 3 ≤ a := by
  obtain ⟨t,Y,hp,hy⟩ := split_low 2 M hM
  have hz : Y.count 2 = 0 := List.count_eq_zero.mpr (fun h => by have := hy 2 h; omega)
  have he : M.count 2 = t := by simpa [hz] using hp.count_eq 2
  refine ⟨Y,?_,hy⟩
  rw [insert_eq,he,show fixed [] = [] by rfl,List.append_nil]
  exact hp

theorem byPair_sound (hs : Sound test) (M : List ℕ) (hM : ∀ a ∈ M, 2 ≤ a)
    (hw : M.sum = 1170) (hl : 2 ≤ M.length)
    (ht : byPair test M.length (M.count 2) = true) : 0 ≤ balance M := by
  obtain ⟨Y,hp,hy⟩ := split_twos M hM
  have he := hp.length_eq
  rw [insert_eq,List.length_append,List.length_append,List.length_replicate,
      show fixed [] = [] by rfl,List.length_nil] at he
  rw [balance_perm hp]
  refine visit_sound hs 592 (xs:=insertBlock 2 (M.count 2) []) (m:=M.length-M.count 2)
    (d:=3) ⟨le_rfl,by omega,hy,hp.sum_eq.symm.trans hw,hl.trans_eq hp.length_eq,?_⟩ ht
  intro a ha
  exact hM _ (hp.mem_iff.mpr (List.mem_append.mpr (.inl ha)))

theorem all_sound (hs : Sound test) (ht : ∀ L z, 2 ≤ L → L ≤ 585 → z ≤ L →
    3*L ≤ 1170+z → (z=L → 2*L=1170) → byPair test L z = true)
    (M : List ℕ) (hM : ∀ a ∈ M, 2 ≤ a) (hw : M.sum = 1170)
    (hl : 2 ≤ M.length) : 0 ≤ balance M := by
  obtain ⟨Y,hp,hy⟩ := split_twos M hM
  have he := hp.length_eq
  have hh := hp.sum_eq
  rw [insert_eq,show fixed [] = [] by rfl,List.append_nil,List.length_append,
      List.length_replicate] at he
  rw [insert_eq,show fixed [] = [] by rfl,List.append_nil,List.sum_append,
      List.sum_replicate,smul_eq_mul] at hh
  have hmin := min_weight _ _ hy
  have hu := min_weight _ _ hM
  apply byPair_sound hs M hM hw hl
  apply ht _ _ hl (by omega) (by omega) (by omega)
  intro h
  rw [List.length_eq_zero_iff.mp (show Y.length = 0 by omega),List.sum_nil] at hh
  omega

end NewSpider.ZeroSearch
