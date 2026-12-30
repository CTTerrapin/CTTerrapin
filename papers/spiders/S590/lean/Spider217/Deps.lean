import SpiderCalc.Scan
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sparse coefficient recurrence

Only the distinct parts of the target monomial can contribute to its
coefficient through the shifts. The reconstruction test handles arbitrary
lists, so no sortedness hypothesis on the target is needed.
-/
namespace Spider

theorem mem_distinctList {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    x ∈ distinctList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinctList]
  | cons a as ih =>
    rw [distinctList]
    split
    · next h =>
      rw [ih,List.mem_cons]
      exact ⟨Or.inr, fun z => z.elim (fun e => e.symm ▸ h) id⟩
    · rw [List.mem_cons, ih, List.mem_cons]

theorem nodup_distinctList {α : Type} [DecidableEq α] (xs : List α) :
    (distinctList xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [distinctList]
    split
    · exact ih
    · next h => exact List.nodup_cons.mpr ⟨fun e => h ((mem_distinctList _ _).mp e),ih⟩

theorem mem_deps {n : Nat} {p : Part} {d : Nat} (h : d ∈ deps n p) :
    2 ≤ d ∧ d ≤ n ∧ addPart d (prevPart d p) = p := by
  simp only [deps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩

private theorem coef_flat (js : List Nat) (f : Nat → Terms) (p : Part) :
    coef (js.flatMap f) p = (js.map (fun j => coef (f j) p)).sum := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.flatMap_cons, coef_append, ih, List.map_cons, List.sum_cons]

private theorem coef_dense (n : Nat) (p : Part) :
    coef (formal n) p = coef (src n) p +
      ∑ j ∈ Finset.range n, (j : Int) * prevCoef (j+1) p (coef (formal (n-(j+1)))) := by
  unfold formal
  have hr : (List.range n).toFinset = Finset.range n := by ext; simp
  rw [expand.eq_1, coef_append, coef_flat, ← List.sum_toFinset _ List.nodup_range, hr]
  apply congrArg (coef (src n) p + ·)
  apply Finset.sum_congr rfl
  intro j hj
  rw [dif_pos (Finset.mem_range.mp hj)]
  by_cases hj0 : j = 0
  · subst j
    simp only [if_true, Nat.cast_zero, zero_mul]
    rfl
  · rw [if_neg hj0, coef_shift]

theorem coef_formal (n : Nat) (p : Part) :
    coef (formal n) p = coef (src n) p +
      ((deps n p).map (fun d => (↑(d-1 : Nat) : Int) * coef (formal (n-d)) (prevPart d p))).sum := by
  let f : Nat → Int := fun d => ((d-1 : Nat) : Int) * prevCoef d p (coef (formal (n-d)))
  have hshift : ∑ d ∈ Finset.range (n+1), f d =
      ∑ j ∈ Finset.range n, (j : Int) * prevCoef (j+1) p (coef (formal (n-(j+1)))) := by
    rw [Finset.sum_range_succ']
    simp [f]
  have hs : (deps n p).toFinset ⊆ Finset.range (n+1) := by
    intro d hd
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_deps (List.mem_toFinset.mp hd)).2.1)
  have hsub : ∑ d ∈ (deps n p).toFinset, f d = ∑ d ∈ Finset.range (n+1), f d := by
    apply Finset.sum_subset hs
    intro d hd hnot
    have hd' : d ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
    by_cases h2 : 2 ≤ d
    · have he : addPart d (prevPart d p) ≠ p := by
        intro he
        apply hnot
        have hm := mem_addPart d (prevPart d p) (by omega)
        rw [he] at hm
        simp [deps, mem_distinctList, hm, h2, hd', he]
      simp only [f, prevCoef, if_neg he, mul_zero]
    · simp only [f, show d-1 = 0 by omega, Nat.cast_zero, zero_mul]
  have hn : (deps n p).Nodup := List.Nodup.filter _ (nodup_distinctList p)
  rw [coef_dense, ← hshift, ← hsub, ← List.sum_toFinset _ hn]
  apply congrArg (coef (src n) p + ·)
  apply Finset.sum_congr rfl
  intro d hd
  have he := (mem_deps (List.mem_toFinset.mp hd)).2.2
  simp only [f, prevCoef, if_pos he]

end Spider
