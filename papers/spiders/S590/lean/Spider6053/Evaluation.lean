import Spider6053.General
import Spider217.Polynomial

/-!
# Evaluation and coefficient sufficiency for all spiders S(a,b,2)

Generalize the homogeneity and evaluation arguments of Spider217.Wellformed and
Spider217.Eval to arbitrary leg lengths. The signed expression is evaluated in
any commutative ring. The final theorem uses the same natural multiplicities
in every finite alphabet.
-/

namespace Spider6053
open Spider hiding formal wf_formal ev_formal ev_formal_general

/-! ## Weights and positive indices -/

private def Valid (n : Nat) (ts : Terms) : Prop :=
  ∀ t ∈ ts, t.1.sum = n ∧ 0 ∉ t.1

private theorem zero_free_ins (d : Nat) (hd : d ≠ 0) (p : Part) (hp : 0 ∉ p) :
    0 ∉ ins d p := by
  induction p with
  | nil => simpa [ins] using Ne.symm hd
  | cons a as ih =>
    have h : 0 ≠ a ∧ 0 ∉ as := by simpa using hp
    unfold ins
    split
    · simpa [hp] using Ne.symm hd
    · simp [h.1, ih h.2]

private theorem sum_inserted (d : Nat) (p : Part) : (ins d p).sum = d + p.sum := by
  induction p with
  | nil => simp [ins]
  | cons a as ih =>
    unfold ins
    split
    · rfl
    · simp only [List.sum_cons, ih]
      omega

private theorem valid_shift {ts : Terms} {m n d : Nat} (k : Int)
    (ht : Valid m ts) (h : d + m = n) : Valid n (shift d k ts) := by
  intro t hmem
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨hs, hz⟩ := ht u hu
  change (addPart d u.1).sum = n ∧ 0 ∉ addPart d u.1
  by_cases hd : d = 0
  · subst d
    simp [addPart, hs, hz, ← h]
  · rw [addPart, if_neg hd, sum_inserted, hs]
    exact ⟨h, zero_free_ins d hd _ hz⟩

private theorem valid_unit (n : Nat) : Valid n (unitPart n) := by
  intro t h
  obtain rfl := List.mem_singleton.mp h
  by_cases hn : n = 0
  · subst n
    simp [addPart]
  · simp [addPart, hn, ins, Ne.symm hn]

private theorem valid_expansion (s : Nat → Terms) (hs : ∀ n, Valid n (s n))
    (n : Nat) : Valid n (expand s n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [expand]
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hs n t h
    obtain ⟨j, hmem, hj⟩ := List.mem_flatMap.mp h
    have hjn := List.mem_range.mp hmem
    simp only [dif_pos hjn] at hj
    split at hj
    · contradiction
    · exact valid_shift (j : Int) (ih (n - (j+1)) (by omega))
        (d := j+1) (by omega) t hj

private theorem valid_source (b n : Nat) : Valid n (source b n) := by
  intro t ht
  simp only [source, List.mem_append] at ht
  rcases ht with (((h | h) | h) | h) | h
  · exact valid_unit n t h
  · split at h
    · exact valid_shift (m := 1) (d := n-1) (ts := [([1],1)]) 1
        (by simp [Valid]) (by omega) t h
    · contradiction
  · split at h
    · exact valid_shift (m := 2) (d := n-2) (ts := [([2],1)]) 2
        (by simp [Valid]) (by omega) t h
    · contradiction
  · split at h
    · exact valid_shift (d := n-(b+1)) (-1) (valid_expansion unitPart valid_unit (b+1))
        (by omega) t h
    · contradiction
  · split at h
    · exact valid_shift (d := n-(b+2)) (-1) (valid_expansion unitPart valid_unit (b+2))
        (by omega) t h
    · contradiction

/-- Each formal monomial has weight n and only positive indices. -/
theorem wf_formal (b n : Nat) : ∀ t ∈ formal b n, t.1.sum = n ∧ 0 ∉ t.1 :=
  valid_expansion (source b) (valid_source b) n

/-! ## Evaluation by the path recurrence -/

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
  exact funext (ev_unit e h₀)

private theorem ev_source (b : Nat) (e p : Nat → R) (h₀ : e 0 = 1) (hp : denom e p = e) :
    (fun n => ev e (source b n)) = e + delay 1 (p 1) e + delay 2 (p 2) e
      - delay (b+1) (p (b+1)) e - delay (b+2) (p (b+2)) e := by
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
  have hn : ev e [] = 0 := by simp [ev]
  funext n
  simp only [Pi.add_apply, Pi.sub_apply, source, ev_append, ev_unit e h₀, apply_ite (ev e),
    ev_shift e h₀, Int.cast_one, Int.cast_neg, he, hn, hv, delay, hp1, hp2]
  split_ifs <;> ring

/-- The source expansion evaluates to a signed sum of products of paths. -/
theorem ev_formal_general (a b : Nat) (e p : Nat → R) (h₀ : e 0 = 1) (hp₀ : p 0 = 1)
    (step : ∀ n, p (n+1) = e (n+1) + ∑ j ∈ Finset.range (n+1),
      (j : R) * e (j+1) * p (n-j)) :
    ev e (formal b (a+b+3)) = p (a+b+3) + p 1 * p (a+b+2) + p 2 * p (a+b+1)
      - p (b+1) * p (a+2) - p (b+2) * p (a+1) := by
  have hp : denom e p = e := by
    funext n
    cases n with
    | zero => simp [denom, h₀, hp₀]
    | succ n =>
      unfold denom
      rw [step n]
      simp only [Nat.succ_sub_succ_eq_sub, add_sub_cancel_right]
  have hf : (fun n => ev e (formal b n)) = p + delay 1 (p 1) p + delay 2 (p 2) p
      - delay (b+1) (p (b+1)) p - delay (b+2) (p (b+2)) p := by
    apply denom_injective e
    rw [formal, denom_expand e h₀, ev_source b e p h₀ hp]
    simp only [denom_sub, denom_add, denom_delay, hp]
  simpa only [Pi.add_apply, Pi.sub_apply, delay, if_pos (by omega : 1 ≤ (a+b+3)),
    if_pos (by omega : 2 ≤ (a+b+3)), if_pos (by omega : (b+1) ≤ (a+b+3)),
    if_pos (by omega : (b+2) ≤ (a+b+3)),
    show a+b+3-1 = a+b+2 by omega, show a+b+3-2 = a+b+1 by omega,
    show a+b+3-(b+1) = a+2 by omega, show a+b+3-(b+2) = a+1 by omega] using congrFun hf (a+b+3)

/-- Specialization to proper colorings of paths over a finite palette. -/
theorem ev_formal (a b : Nat) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R) :
    ev (elem x) (formal b (a+b+3)) = path x (a+b+3) + path x 1 * path x (a+b+2) + path x 2 * path x (a+b+1)
      - path x (b+1) * path x (a+2) - path x (b+2) * path x (a+1) :=
  ev_formal_general a b (elem x) (path x) (elem_zero x) (path_zero x) (path_step x)

/-! ## Proper colorings and the elementary expansion -/

universe u v

/-- The graph coloring sum is the evaluation of the formal expression. -/
theorem chromatic_eq_formal (a b : Nat) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → R) :
    chromatic x a b 2 = ev (elem x) (formal b (a+b+3)) := by
  rw [chromatic_eq_spider, spider_two, ev_formal]

/-- Nonnegative collected coefficients give one expansion for all color weights. -/
theorem uniform_of_coef (a b : Nat) (hn : ∀ p, 0 ≤ coef (formal b (a+b+3)) p) :
    UniformExpansion.{u,v} a b 2 := by
  obtain ⟨ns,hw,he⟩ := positive_repr.{u} _ _ (wf_formal b (a+b+3)) hn
  refine ⟨ns,hw,?_⟩
  intro ι _ _ R _ x
  exact (chromatic_eq_formal a b x).trans (he (elem x))

/-- Coefficient sufficiency in the stable polynomial formulation. -/
theorem positive_of_coef (a b : Nat) (hn : ∀ p, 0 ≤ coef (formal b (a+b+3)) p) :
    EPositive a b 2 :=
  to_polynomial (uniform_of_coef a b hn)

end Spider6053
