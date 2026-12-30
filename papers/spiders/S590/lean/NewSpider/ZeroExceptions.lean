import NewSpider.ZeroTraversal

/-! # Recursive modular shortcut

In a failing family every nonmultiple in an actual counterexample
must fail its individual distinguishing test. Retain these candidates,
then fix the largest such label. In particular a second copy of the
same label is still represented in the recursive search.
-/
namespace NewSpider.ZeroSearch
open OneSearch

variable {test : Test} {xs : Blocks} {d m : ℕ} {Y : List ℕ}

theorem largest (p : ℕ) (Y : List ℕ) (hy : ¬ ∀ x ∈ Y, x % p = 0) :
    ∃ x ∈ Y, x % p ≠ 0 ∧ ∀ a ∈ Y, a % p ≠ 0 → a ≤ x := by
  let s := Y.toFinset.filter (fun a => a % p ≠ 0)
  have h : s.Nonempty := by
    push_neg at hy
    obtain ⟨x,hx,hp⟩ := hy
    exact ⟨x,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,hp⟩⟩
  obtain ⟨hx,hp⟩ := Finset.mem_filter.mp (Finset.max'_mem s h)
  refine ⟨s.max' h,List.mem_toFinset.mp hx,hp,?_⟩
  intro a ha hpa
  exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha,hpa⟩)

theorem exceptions_sound (hs : Sound test) (p : ℕ) (hp : 0 < p) (dep : ℕ)
    (h : Node xs (2*p) m Y) (cs : List ℕ)
    (hc : ∀ x ∈ Y, x % p ≠ 0 → x ∈ cs)
    (ht : exceptions test p dep xs m cs = true) :
    0 ≤ balance (fixed xs ++ Y) := by
  induction dep generalizing xs m Y cs with
  | zero => simp [exceptions] at ht
  | succ dep ih =>
    rw [exceptions] at ht
    dsimp only at ht
    obtain ⟨hm,hr⟩ := Bool.and_eq_true _ _ |>.mp ht
    by_cases hy : ∀ x ∈ Y, x % p = 0
    · exact multiples_sound hs h hp hy hm
    obtain ⟨x,hx,hxp,maximal⟩ := largest p Y hy
    let bad := cs.filter fun a =>
      a ≤ 1170 - weight xs - (m-1)*(2*p) && (m != 1 || weight xs + a == 1170)
      && !check test false 1 ((a,1)::xs) (2*p) (m-1)
    by_contra hneg
    have hb (a : ℕ) (ha : a ∈ Y) (hpa : a % p ≠ 0) : a ∈ bad := by
      refine List.mem_filter.mpr ⟨hc a ha hpa,?_⟩
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne,
        beq_iff_eq,Bool.not_eq_true']
      have ha' := h.range ha
      refine ⟨⟨ha'.1,or_iff_not_imp_left.mpr (fun e => ha'.2 (not_not.mp e))⟩,?_⟩
      apply Bool.eq_false_iff.mpr
      intro hcheck
      have he := List.perm_cons_erase ha
      apply hneg
      rw [h.transferOne he]
      exact plain hs (h.takeOne he) hcheck
    have hx' := List.perm_cons_erase hx
    specialize ih (h.takeOne hx') (bad.filter (fun a => a ≤ x))
      (by
        intro a ha hpa
        have ha' : a ∈ Y := hx'.mem_iff.mpr (List.mem_cons_of_mem _ ha)
        exact List.mem_filter.mpr ⟨hb a ha' hpa,decide_eq_true (maximal a ha' hpa)⟩)
      (List.all_eq_true.mp hr x (hb x hx hxp))
    exact hneg ((h.transferOne hx').symm ▸ ih)

theorem shortcuts_sound (hs : Sound test) (h : Node xs d m Y)
    (ht : shortcuts test xs d m = true) : 0 ≤ balance (fixed xs ++ Y) := by
  simp only [shortcuts,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ht
  rcases ht with ((⟨⟨⟨⟨⟨⟨hd,_⟩,_⟩,_⟩,_⟩,_⟩,hEx⟩ | ⟨_,h7⟩) | ⟨_,h5⟩) | ⟨_,h2⟩
  · have he : d = 2*(d/2) := by omega
    have hp : 0 < d/2 := by omega
    apply exceptions_sound hs (d/2) hp 8 _ _ _ hEx
    · rw [← he]; exact h
    · exact fun _ hx ha => h.mem_candidates hx ha
  · exact skip_sound hs h (by decide : 0 < 7) h7
  · exact skip_sound hs h (by decide : 0 < 5) h5
  · exact skip_sound hs h (by decide : 0 < 2) h2

end NewSpider.ZeroSearch
