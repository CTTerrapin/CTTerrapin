import Transfer

namespace Grid
open Finset

/-- Average the guard class first, then average the lattice over the
remaining vertices only. This accounts for coincidences on the rim. -/
theorem rectangle_bound {g : Kind} {r m a : ℕ} (cert : Windows g r m a)
    (hm : 0 < m) (hr : 0 < r) (w h : ℕ) (hw : 2*r+1 ≤ w) (hh : 2*r+1 ≤ h) :
    ∃ D, porous g w h D ∧ 3*m*D.card ≤ 3*(w*h) + (2*w+2*h-4)*(m-1) := by
  obtain ⟨t,ht,ct⟩ := small_class (rim w h) (fun p => p.1+p.2) 3 (by decide)
  let A := (rim w h).filter fun p => (p.1+p.2) % 3 = t
  let B := box w h \ A
  have ha : A ⊆ box w h := (filter_subset _ _).trans (filter_subset _ _)
  have hba : B.card + A.card = w*h := by
    have := card_sdiff_add_card_eq_card ha
    simpa only [B,box,card_product,card_range] using this
  have hct : A.card * 3 ≤ 2*w+2*h-4 :=
    ((Nat.le_div_iff_mul_le (by decide : 0 < 3)).mp ct).trans (rim_card (by omega) (by omega))
  obtain ⟨s,hs,cs⟩ := small_class B (line a) m hm
  let F := B.filter fun p => line a p % m = s
  have hf : F.card * m ≤ B.card := (Nat.le_div_iff_mul_le hm).mp cs
  have sub : layout w h m a s t ⊆ F ∪ A := by
    intro x hx
    apply mem_union.mpr
    rcases mem_union.mp hx with hx | hx
    · by_cases he : x ∈ A
      · exact Or.inr he
      exact Or.inl (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hx).1,he⟩,(mem_filter.mp hx).2⟩)
    · exact Or.inr hx
  refine ⟨_, transfer cert hw hh hs ht, ?_⟩
  apply (Nat.mul_le_mul_left (3*m) ((card_le_card sub).trans (card_union_le F A))).trans
  calc
    _ = 3*(F.card*m+A.card) + A.card*3*(m-1) := by
      conv_lhs => rw [show m = m - 1 + 1 by omega]
      conv_rhs => lhs; rhs; lhs; rhs; rw [show m = m - 1 + 1 by omega]
      ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left 3 (by omega)) (Nat.mul_le_mul_right _ hct)

end Grid
