import Spider217.Defs
import Mathlib.Tactic.Ring

/-!
# Removing the shortest leg of a three-legged spider

The identities below are proved from finite proper-coloring sums. No assumption
on the sign of a coefficient, or on the spider decomposition, is used here.
-/

namespace Spider

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (x : ι → R)

/-- Color a path starting with a distinguished internal vertex.
Shifting the distinguished vertex one step does not change the answer. -/
private theorem shift (a b : ℕ) :
    (∑ t, x t * ray x a t * ray x (b+1) t) =
    (∑ t, x t * ray x (a+1) t * ray x b t) := by
  have h : (∑ t, x t * ray x a t * ray x (b+1) t) -
      (∑ t, x t * ray x (a+1) t * ray x b t) =
      path x (a+1) * path x (b+1) - path x (b+1) * path x (a+1) := by
    conv_rhs =>
      lhs; lhs; rw [path_succ]
    conv_rhs =>
      rhs; lhs; rw [path_succ]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro t _
    rw [ray_succ_eq, ray_succ_eq]
    ring
  rw [mul_comm (path x (a+1)), sub_self] at h
  exact sub_eq_zero.mp h

theorem join_rays (a b : ℕ) :
    (∑ t, x t * ray x a t * ray x b t) = path x (a+b+1) := by
  induction b generalizing a with
  | zero => simp only [ray_zero, mul_one, Nat.add_zero, path_succ]
  | succ b ih =>
    rw [shift, ih]
    congr 1
    omega

/-- Transfer one edge of the last leg to the first leg, accounting for the
two endpoint terms. -/
theorem spider_step (a b c : ℕ) :
    spider x a b (c+1) - spider x (a+1) b c =
      path x (a+b+1) * path x (c+1) - path x (b+c+1) * path x (a+1) := by
  rw [spider, spider, ← join_rays x a b, ← join_rays x b c,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [ray_succ_eq, ray_succ_eq]
  ring

theorem spider_zero (a b : ℕ) :
    spider x a b 0 = path x (a+b+1) := by
  simp only [spider, ray_zero, mul_one, join_rays]

/-- The two edge transfers needed for an arbitrary spider of the form (a,b,2). -/
theorem spider_two (a b : ℕ) :
    spider x a b 2 = path x (a+b+3) + path x 1 * path x (a+b+2) +
      path x 2 * path x (a+b+1) - path x (b+1) * path x (a+2) -
      path x (b+2) * path x (a+1) := by
  have h := spider_step x a b 1
  have k := spider_step x (a+1) b 0
  rw [spider_zero, show a+1+1+b+1 = a+b+3 by omega,
    show a+1+b+1 = a+b+2 by omega] at k
  rw [sub_eq_iff_eq_add.mp h, sub_eq_iff_eq_add.mp k]
  simp only [Nat.add_zero]
  ring

theorem spider217 :
    spider x 193 21 2 = path x 217 + path x 1 * path x 216 +
      path x 2 * path x 215 - path x 22 * path x 195 - path x 23 * path x 194 :=
  spider_two x 193 21

end Spider
