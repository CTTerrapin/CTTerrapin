import Spider217.Path
import Spider217.EVDefs
import Mathlib.Tactic.Ring

/-!
# Evaluation of the signed expansion

Work with arbitrary commutative rings. Multiplication by the path-series
denominator is injective on sequences, by induction on the degree.
Its action commutes with shifts and signed scalars.
-/

namespace Spider

variable {R : Type*} [CommRing R]

private theorem ev_ins (e : Nat → R) (d : Nat) (p : Part) :
    ((ins d p).map e).prod = e d * (p.map e).prod := by
  induction p with
  | nil => simp [ins]
  | cons a p ih =>
    by_cases h : d ≤ a
    · simp [ins,h]
    · simp [ins,h,ih,mul_left_comm]

private theorem ev_addPart (e : Nat → R) (h₀ : e 0 = 1) (d : Nat) (p : Part) :
    ((addPart d p).map e).prod = e d * (p.map e).prod := by
  by_cases h : d = 0
  · simp [addPart, h, h₀]
  · simp [addPart, h, ev_ins]

theorem ev_shift (e : Nat → R) (h₀ : e 0 = 1) (d : Nat) (k : Int) (ts : Terms) :
    ev e (shift d k ts) = (k : R) * e d * ev e ts := by
  unfold ev shift
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, ev_addPart e h₀, Int.cast_mul]
  ring

private theorem ev_append (e : Nat → R) (ts us : Terms) :
    ev e (ts ++ us) = ev e ts + ev e us := by
  simp [ev]

private theorem ev_flat_range (e : Nat → R) (f : Nat → Terms) (n : Nat) :
    ev e ((List.range n).flatMap f) = ∑ j ∈ Finset.range n, ev e (f j) := by
  induction n with
  | zero => simp [ev]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ev_append, ih, Finset.sum_range_succ]
    simp

/-- Coefficients of the product of the path-series denominator with a sequence. -/
private def denom (e f : Nat → R) (n : Nat) : R :=
  f n - ∑ j ∈ Finset.range n, (j : R) * e (j+1) * f (n-(j+1))

private theorem denom_expand (e : Nat → R) (h₀ : e 0 = 1) (s : Nat → Terms) :
    denom e (fun n => ev e (expand s n)) = fun n => ev e (s n) := by
  funext n
  simp only [denom]
  rw [expand.eq_1 s n, ev_append, ev_flat_range]
  apply sub_eq_iff_eq_add.mpr
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [dif_pos (Finset.mem_range.mp hj)]
  by_cases h : j = 0
  · simp [h, ev]
  · rw [if_neg h, ev_shift e h₀]
    simp

private theorem denom_injective (e : Nat → R) : Function.Injective (denom e) := by
  intro f g h
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := congrFun h n
    unfold denom at hn
    have hs : (∑ j ∈ Finset.range n, (j : R) * e (j+1) * f (n-(j+1))) =
              (∑ j ∈ Finset.range n, (j : R) * e (j+1) * g (n-(j+1))) := by
      apply Finset.sum_congr rfl
      intro j hj
      have := Finset.mem_range.mp hj
      rw [ih (n-(j+1)) (by omega)]
    rw [hs] at hn
    exact sub_left_injective hn

private theorem denom_add (e f g : Nat → R) :
    denom e (f + g) = denom e f + denom e g := by
  funext n
  simp only [denom, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private theorem denom_sub (e f g : Nat → R) :
    denom e (f - g) = denom e f - denom e g := by
  funext n
  simp only [denom, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

private def delay (m : Nat) (a : R) (f : Nat → R) (n : Nat) : R :=
  if m ≤ n then a * f (n-m) else 0

private theorem denom_delay (e f : Nat → R) (m : Nat) (a : R) :
    denom e (delay m a f) = delay m a (denom e f) := by
  funext n
  by_cases h : m ≤ n
  · unfold denom delay
    rw [if_pos h, if_pos h, mul_sub, Finset.mul_sum]
    congr 1
    symm
    apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (Nat.sub_le n m))
    · intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hj
      rw [if_neg (by omega), mul_zero]
    · intro j hj
      have := Finset.mem_range.mp hj
      rw [if_pos (by omega), show n - (j+1) - m = n - m - (j+1) by omega]
      ring
  · unfold denom delay
    rw [if_neg h, if_neg h, Finset.sum_eq_zero, sub_zero]
    intro j _
    rw [if_neg (by omega), mul_zero]

private theorem ev_pathTerms (e p : Nat → R) (h₀ : e 0 = 1) (hp : denom e p = e) :
    (fun n => ev e (pathTerms n)) = p := by
  apply denom_injective e
  rw [hp, pathTerms, denom_expand e h₀]
  funext n
  simp only [unitPart, ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ev_addPart e h₀, List.prod_nil, Int.cast_one, mul_one, one_mul, add_zero]

private theorem ev_src (e p : Nat → R) (h₀ : e 0 = 1) (hp : denom e p = e) :
    (fun n => ev e (src n)) = e + delay 1 (p 1) e + delay 2 (p 2) e
      - delay 22 (p 22) e - delay 23 (p 23) e := by
  have hp1 : p 1 = e 1 := by
    have h := congrFun hp 1
    simpa [denom] using h
  have hp2 : p 2 = 2 * e 2 := by
    have h := congrFun hp 2
    have h0 := congrFun hp 0
    simp [denom,h₀] at h0
    simp [denom, Finset.sum_range_succ, h0] at h
    rw [sub_eq_iff_eq_add.mp h]
    ring
  have hv (k : Nat) : ev e (pathTerms k) = p k := congrFun (ev_pathTerms e p h₀ hp) k
  have he (k : Nat) : ev e [([k], 1)] = e k := by simp [ev]
  have hu (k : Nat) : ev e (unitPart k) = e k := by
    simp [unitPart, ev, ev_addPart e h₀]
  have hn : ev e [] = 0 := by simp [ev]
  funext n
  simp only [Pi.add_apply, Pi.sub_apply, src, ev_append, hu, apply_ite (ev e),
    ev_shift e h₀, Int.cast_one, Int.cast_neg, he, hn, hv, delay, hp1, hp2]
  split_ifs <;> ring

/-- The source expansion evaluates to a signed sum of products of paths. -/
theorem ev_formal_general (e p : Nat → R) (h₀ : e 0 = 1) (hp₀ : p 0 = 1)
    (step : ∀ n, p (n+1) = e (n+1) + ∑ j ∈ Finset.range (n+1),
      (j : R) * e (j+1) * p (n-j)) :
    ev e (formal 217) = p 217 + p 1 * p 216 + p 2 * p 215 - p 22 * p 195 - p 23 * p 194 := by
  have hp : denom e p = e := by
    funext n
    cases n with
    | zero => simp [denom, h₀, hp₀]
    | succ n =>
      unfold denom
      rw [step n]
      simp only [Nat.succ_sub_succ_eq_sub, add_sub_cancel_right]
  have hf : (fun n => ev e (formal n)) = p + delay 1 (p 1) p + delay 2 (p 2) p
      - delay 22 (p 22) p - delay 23 (p 23) p := by
    apply denom_injective e
    rw [formal, denom_expand e h₀, ev_src e p h₀ hp]
    simp only [denom_sub, denom_add, denom_delay, hp]
  simpa only [Pi.add_apply, Pi.sub_apply, delay, if_pos (by decide : 1 ≤ 217),
    if_pos (by decide : 2 ≤ 217), if_pos (by decide : 22 ≤ 217),
    if_pos (by decide : 23 ≤ 217)] using congrFun hf 217

/-- Specialization to proper colorings of paths over a finite palette. -/
theorem ev_formal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) :
    ev (elem x) (formal 217) = path x 217 + path x 1 * path x 216 + path x 2 * path x 215
      - path x 22 * path x 195 - path x 23 * path x 194 :=
  ev_formal_general (elem x) (path x) (elem_zero x) (path_zero x) (path_step x)

end Spider
