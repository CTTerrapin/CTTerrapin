import Spider6053.Spec

/-!
# Specialized path and spider identities

Evaluate the path recursion at the three selected elementary degrees.
The source identity is valid even at degree b+2 where the last shift
leaves a path of degree zero.
-/

namespace Spider6053.Negative
open Spider hiding formal
open MvPolynomial

noncomputable def P (w : Witness) (n : Nat) : MvPolynomial (Fin 3) ℤ :=
  ev (spec w) (pathTerms n)

/-! ## Denominator identities for the specialization -/

variable {R : Type*} [CommRing R]

private theorem ev_unit (e : Nat → R) (h₀ : e 0 = 1) (k : Nat) :
    ev e (unitPart k) = e k := by
  by_cases h : k = 0 <;> simp [unitPart, ev, addPart, h, h₀, ins]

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

private theorem denom_P (w : Witness) : denom (spec w) (P w) = spec w := by
  have h0 : spec w 0 = 1 := by simp [spec]
  unfold P pathTerms
  rw [denom_expand _ h0]
  exact funext (ev_unit _ h0)

private theorem third_gt (w : Witness) (hw : valid w) : w.k < third w := by
  have := hw.2.2.2.1
  unfold third
  split <;> omega

private theorem spec_small (w : Witness) (hw : valid w) (d : Nat)
    (hd : 0 < d) (hd' : d < w.h) : spec w d = 0 := by
  have := third_gt w hw
  have := hw.2.2.1
  unfold spec
  split_ifs <;> first | rfl | omega

/-- The specialized denominator has exactly three active terms. -/
theorem P_step (w : Witness) (hw : valid w) (n : Nat) :
    P w n = spec w n +
      (if w.h ≤ n then ((w.h-1 : Nat) : MvPolynomial (Fin 3) ℤ) * (X 0 * P w (n-w.h)) else 0) +
      (if w.k ≤ n then ((w.k-1 : Nat) : MvPolynomial (Fin 3) ℤ) * (X 1 * P w (n-w.k)) else 0) +
      (if third w ≤ n then ((third w-1 : Nat) : MvPolynomial (Fin 3) ℤ) *
        (X 2 * P w (n-third w)) else 0) := by
  have ht := third_gt w hw
  have hk := hw.2.2.1
  have hh := hw.1
  have h := congrFun (denom_P w) n
  unfold denom at h
  let term (d : ℕ) (i : Fin 3) : MvPolynomial (Fin 3) ℤ :=
    ((d-1 : Nat) : MvPolynomial (Fin 3) ℤ) * (X i * P w (n-d))
  have step (j : ℕ) :
      (j : MvPolynomial (Fin 3) ℤ) * spec w (j+1) * P w (n-(j+1)) =
        (if j = w.h-1 then term w.h 0 else 0) +
        (if j = w.k-1 then term w.k 1 else 0) +
        (if j = third w-1 then term (third w) 2 else 0) := by
    have eq (d : ℕ) (hd : 0 < d) : j+1 = d ↔ j = d-1 := by omega
    simp only [spec, Nat.succ_ne_zero, ite_false, eq w.h (by omega), eq w.k (by omega),
      eq (third w) (by omega)]
    split_ifs <;> try subst j
    all_goals first
      | omega
      | simp only [term, show w.h-1+1 = w.h by omega, show w.k-1+1 = w.k by omega,
          show third w-1+1 = third w by omega, mul_assoc, zero_mul, mul_zero, add_zero, zero_add]
  rw [sub_eq_iff_eq_add.mp h]
  simp only [step, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range,
    show w.h-1 < n ↔ w.h ≤ n by omega, show w.k-1 < n ↔ w.k ≤ n by omega,
    show third w-1 < n ↔ third w ≤ n by omega, term, add_assoc]

/-- Low degrees one and two vanish in the specialization. -/
theorem ev_formal_spec (w : Witness) (hw : valid w) (n : Nat) (hn : w.b+2 ≤ n) :
    ev (spec w) (formal w.b n) = P w n - P w (w.b+1) * P w (n-(w.b+1)) -
      P w (w.b+2) * P w (n-(w.b+2)) := by
  have h0 : spec w 0 = 1 := by simp [spec]
  have hh := hw.1
  have h1 := spec_small w hw 1 (by decide) (by omega)
  have h2 := spec_small w hw 2 (by decide) (by omega)
  have h : (fun i => ev (spec w) (formal w.b i)) =
      P w - delay (w.b+1) (P w (w.b+1)) (P w) -
        delay (w.b+2) (P w (w.b+2)) (P w) := by
    apply denom_injective (spec w)
    rw [formal, denom_expand _ h0]
    simp only [denom_sub, denom_delay, denom_P]
    funext i
    have he (k : Nat) : ev (spec w) [([k], 1)] = spec w k := by simp [ev]
    have hz : ev (spec w) [] = 0 := by simp [ev]
    simp only [Pi.sub_apply, source, ev_append, ev_unit _ h0, apply_ite (ev (spec w)),
      ev_shift _ h0, Int.cast_neg, Int.cast_one, he, h1, h2, hz, delay, P]
    split_ifs <;> ring
  simpa only [Pi.sub_apply, delay, if_pos hn, if_pos (show w.b+1 ≤ n by omega)]
    using congrFun h n

end Spider6053.Negative
