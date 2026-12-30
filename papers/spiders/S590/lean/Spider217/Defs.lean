import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Proper colorings of paths and three-legged spiders

A color `t` carries weight `x t`. All sums and products are finite. A ray with
`n` new vertices begins at an already colored vertex of color `t`. Recursively
summing over its next color subject to inequality enumerates exactly the proper
extensions. The initial vertex's weight is not included in the ray.
-/

namespace Spider

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Proper extensions along a leg of the specified number of edges. -/
def ray (x : ι → R) : ℕ → ι → R
  | 0, _ => 1
  | n+1, t => ∑ s, if s = t then 0 else x s * ray x n s

/-- Weighted proper colorings of a path on the specified number of vertices. -/
def path (x : ι → R) : ℕ → R
  | 0 => 1
  | n+1 => ∑ t, x t * ray x n t

/-- Weighted proper colorings of the spider with the given leg lengths.
The central vertex is colored first and the three legs then vary independently. -/
def spider (x : ι → R) (a b c : ℕ) : R :=
  ∑ t, x t * ray x a t * ray x b t * ray x c t

variable (x : ι → R)

theorem ray_zero (t : ι) : ray x 0 t = 1 := by rw [ray]

theorem path_zero : path x 0 = 1 := by rw [path]

theorem path_succ (n : ℕ) : path x (n+1) = ∑ t, x t * ray x n t := by
  rw [path]

theorem ray_succ_eq (n : ℕ) (t : ι) :
    ray x (n+1) t = path x (n+1) - x t * ray x n t := by
  rw [ray, path_succ]
  have h : (∑ s, if s = t then x s * ray x n s else 0) = x t * ray x n t := by
    simp
  rw [← h]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases e : s = t <;> simp [e]

end Spider
