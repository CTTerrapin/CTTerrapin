import Spider217.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Paths in elementary coordinates

Finite subsets of the color set give elementary functions. Marking a color in a
subset and peeling the first edge of a ray give two finite convolution identities.
The resulting path formula works over an arbitrary commutative ring, without
division by any natural number or the use of power series.
-/

namespace Spider

open Finset

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (x : ι → R)

/-- The degree-`n` elementary symmetric function evaluated on the color weights. -/
def elem (n : ℕ) : R :=
  ∑ s ∈ powersetCard n (univ : Finset ι), ∏ i ∈ s, x i

private def away (t : ι) (n : ℕ) : R :=
  ∑ s ∈ (powersetCard n (univ : Finset ι)).filter (fun s => t ∉ s), ∏ i ∈ s, x i

omit [DecidableEq ι] in
theorem elem_zero : elem x 0 = 1 := by
  simp [elem, powersetCard_zero]

private theorem away_zero (t : ι) : away x t 0 = 1 := by
  simp [away, powersetCard_zero, sum_filter]

private theorem mark (t : ι) (j : ℕ) :
    x t * away x t j =
    ∑ s ∈ (powersetCard (j+1) (univ : Finset ι)).filter (fun s => t ∈ s), ∏ i ∈ s, x i := by
  unfold away
  rw [mul_sum]
  refine sum_bij' (fun s _ => insert t s) (fun s _ => s.erase t) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨h, h'⟩ := mem_filter.mp hs
    simp [card_insert_of_not_mem h', (mem_powersetCard.mp h).2]
  · intro s hs
    obtain ⟨h, h'⟩ := mem_filter.mp hs
    simp [card_erase_of_mem h', (mem_powersetCard.mp h).2]
  · intro s hs
    exact erase_insert (mem_filter.mp hs).2
  · intro s hs
    exact insert_erase (mem_filter.mp hs).2
  · intro s hs
    exact (prod_insert (mem_filter.mp hs).2).symm

private theorem elem_split (t : ι) (j : ℕ) :
    elem x (j+1) = x t * away x t j + away x t (j+1) := by
  rw [mark]
  exact (sum_filter_add_sum_filter_not _ (fun s => t ∈ s) (fun s => ∏ i ∈ s, x i)).symm

private theorem count_marks (j : ℕ) :
    (∑ t, x t * away x t j) = ((j : R)+1) * elem x (j+1) := by
  simp_rw [mark, sum_filter]
  unfold elem
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
    (mem_powersetCard.mp hs).2, Nat.cast_add, Nat.cast_one]

/-- The contribution from subsets containing t cancels the extensions forbidden
    because they start with the fixed color t. -/
private theorem conv_ray (t : ι) (n : ℕ) :
    (∑ j ∈ range (n+1), elem x j * ray x (n-j) t) =
    ∑ j ∈ range (n+1), away x t j * path x (n-j) := by
  have h :
      (∑ j ∈ range (n+1), (elem x j - away x t j) * ray x (n-j) t) =
      ∑ j ∈ range (n+1), away x t j * (path x (n-j) - ray x (n-j) t) := by
    rw [sum_range_succ', sum_range_succ (fun j => away x t j * (path x (n-j) - ray x (n-j) t))]
    simp only [elem_zero, away_zero, sub_self, zero_mul, Nat.sub_self, path_zero, ray_zero,
      mul_zero, add_zero]
    apply sum_congr rfl
    intro j hj
    have he : n - j = n - (j+1) + 1 := by
      have := mem_range.mp hj
      omega
    rw [he, elem_split, ray_succ_eq]
    ring
  simp only [sub_mul, mul_sub, sum_sub_distrib] at h
  exact sub_left_inj.mp h

private theorem marked_conv (n : ℕ) :
    (∑ j ∈ range (n+1), elem x j * path x (n-j+1)) =
    ∑ j ∈ range (n+1), ((j : R)+1) * elem x (j+1) * path x (n-j) := by
  simp_rw [path_succ, ← count_marks, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := range (n+1))]
  apply sum_congr rfl
  intro t _
  conv_lhs => arg 2; ext j; rw [mul_left_comm]
  simp_rw [mul_assoc, ← mul_sum]
  rw [conv_ray]

theorem path_step (n : ℕ) :
    path x (n+1) = elem x (n+1) +
    ∑ j ∈ range (n+1), (j : R) * elem x (j+1) * path x (n-j) := by
  have h := marked_conv x n
  rw [sum_range_succ'] at h
  simp only [elem_zero, Nat.sub_zero, one_mul, add_mul, sum_add_distrib] at h
  rw [sum_range_succ (fun j => elem x (j+1) * path x (n-j)), Nat.sub_self, path_zero,
      mul_one] at h
  have h' : (∑ j ∈ range n, elem x (j+1) * path x (n-(j+1)+1)) =
      ∑ j ∈ range n, elem x (j+1) * path x (n-j) := by
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [show n - (j+1) + 1 = n-j by omega]
  rw [h', add_comm, ← add_assoc, add_comm _ (elem x (n+1)), ← add_assoc] at h
  exact add_right_cancel h

end Spider
