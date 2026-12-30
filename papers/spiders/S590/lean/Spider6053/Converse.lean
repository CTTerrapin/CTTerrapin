import Spider6053.Evaluation
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Negative witnesses for spiders S(a,b,2)

Use the independence of the first n elementary symmetric polynomials in n
variables to lift a positive graph expansion to independent indeterminates.
Insertion keeps terms sorted, so each formal list key identifies one monomial.
-/

namespace Spider6053
open Spider hiding formal wf_formal
open MvPolynomial

noncomputable section

/-! ## Substitution in bounded degree -/

private def vars (n : ℕ) (hn : 0 < n) (k : ℕ) : MvPolynomial (Fin n) ℤ :=
  X ⟨(k-1) % n, Nat.mod_lt _ hn⟩

variable {R : Type*} [CommRing R]

private theorem vars_map (n : ℕ) (hn : 0 < n) (e : ℕ → R)
    (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    aeval (fun i : Fin n => e (i.val+1)) (vars n hn k) = e k := by
  rw [vars, aeval_X]
  simp only [Nat.mod_eq_of_lt (show k-1 < n by omega), Nat.sub_add_cancel hk]

private theorem map_ev (n : ℕ) (hn : 0 < n) (e : ℕ → R) (ts : Terms)
    (hw : ∀ t ∈ ts, t.1.sum = n ∧ 0 ∉ t.1) :
    aeval (fun i : Fin n => e (i.val+1)) (ev (vars n hn) ts) = ev e ts := by
  unfold ev
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨hs,hz⟩ := hw t ht
  simp only [Function.comp_apply, map_mul, map_intCast, map_list_prod, List.map_map]
  congr 2
  apply List.map_congr_left
  intro k hk
  apply vars_map
  · exact Nat.pos_of_ne_zero (fun h => hz (h ▸ hk))
  · exact (List.le_sum_of_mem hk).trans_eq hs

private theorem map_expansion (n : ℕ) (hn : 0 < n) (e : ℕ → R)
    (A : Nat.Partition n → ℕ) :
    aeval (fun i : Fin n => e (i.val+1))
      (∑ μ, A μ • (μ.parts.map (vars n hn)).prod) =
      ∑ μ, A μ • (μ.parts.map e).prod := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [map_nsmul, map_multiset_prod, Multiset.map_map]
  congr 2
  apply Multiset.map_congr rfl
  intro k hk
  exact vars_map n hn e k (μ.parts_pos hk) ((Multiset.le_sum_of_mem hk).trans_eq μ.parts_sum)

/-- Replace the elementary symmetric polynomials by free variables. -/
theorem symbolic_of_positive (a b : ℕ) (h : EPositive a b 2) :
    ∃ A : Nat.Partition (a+b+3) → ℕ,
      ev (X : ℕ → MvPolynomial ℕ ℤ) (formal b (a+b+3)) =
        ∑ μ, A μ • (μ.parts.map X).prod := by
  obtain ⟨A,hA⟩ := h
  let n := a+b+3
  have hn : 0 < n := by omega
  have he : ev (vars n hn) (formal b n) = ∑ μ, A μ • (μ.parts.map (vars n hn)).prod := by
    apply esymmAlgHom_fin_injective ℤ (le_refl n)
    apply Subtype.ext
    rw [esymmAlgHom_apply, esymmAlgHom_apply, map_ev _ _ _ _ (wf_formal b n),
      map_expansion]
    exact (chromatic_eq_formal a b (X : Fin n → MvPolynomial (Fin n) ℤ)).symm.trans (hA n)
  refine ⟨A, ?_⟩
  have hX := congrArg (aeval (fun i : Fin n => (X (i.val+1) : MvPolynomial ℕ ℤ))) he
  rw [map_ev _ _ _ _ (wf_formal b n), map_expansion] at hX
  exact hX

/-! ## Sorted representatives -/

private theorem ins_mem (d k : ℕ) (p : Part) :
    k ∈ ins d p ↔ k = d ∨ k ∈ p := by
  induction p with
  | nil => simp [ins]
  | cons a p ih =>
    unfold ins
    split
    · simp
    · simp [ih, or_left_comm]

private theorem ins_sorted (d : ℕ) {p : Part} (hp : p.Pairwise (· ≤ ·)) :
    (ins d p).Pairwise (· ≤ ·) := by
  induction p with
  | nil => simp [ins]
  | cons a p ih =>
    obtain ⟨ha,hs⟩ := List.pairwise_cons.mp hp
    unfold ins
    split
    next h =>
      refine List.pairwise_cons.mpr ⟨?_, hp⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact h
      · exact h.trans (ha k hk)
    next h =>
      refine List.pairwise_cons.mpr ⟨?_, ih hs⟩
      intro k hk
      rcases (ins_mem d k p).mp hk with rfl | hk
      · exact le_of_not_ge h
      · exact ha k hk

private theorem addPart_sorted (d : ℕ) {p : Part} (hp : p.Pairwise (· ≤ ·)) :
    (addPart d p).Pairwise (· ≤ ·) := by
  unfold addPart
  split
  · exact hp
  · exact ins_sorted d hp

private def Ordered (ts : Terms) : Prop := ∀ t ∈ ts, t.1.Pairwise (· ≤ ·)

private theorem ordered_shift (d : ℕ) (k : ℤ) {ts : Terms} (h : Ordered ts) :
    Ordered (shift d k ts) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact addPart_sorted _ (h u hu)

private theorem ordered_unit (n : ℕ) : Ordered (unitPart n) := by
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact addPart_sorted n List.Pairwise.nil

private theorem ordered_expansion (s : ℕ → Terms) (hs : ∀ n, Ordered (s n))
    (n : ℕ) : Ordered (expand s n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [expand]
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hs n t h
    obtain ⟨j,hj,ht⟩ := List.mem_flatMap.mp h
    have hjn := List.mem_range.mp hj
    simp only [dif_pos hjn] at ht
    split at ht
    · contradiction
    · exact ordered_shift (j+1) j (ih (n-(j+1)) (by omega)) t ht

private theorem ordered_source (b n : ℕ) : Ordered (source b n) := by
  intro t ht
  simp only [source, List.mem_append] at ht
  rcases ht with (((h | h) | h) | h) | h
  · exact ordered_unit n t h
  · split at h
    · exact ordered_shift (n-1) 1 (ts := [([1],1)]) (by simp [Ordered]) t h
    · contradiction
  · split at h
    · exact ordered_shift (n-2) 2 (ts := [([2],1)]) (by simp [Ordered]) t h
    · contradiction
  · split at h
    · exact ordered_shift (n-(b+1)) (-1) (ordered_expansion unitPart ordered_unit (b+1)) t h
    · contradiction
  · split at h
    · exact ordered_shift (n-(b+2)) (-1) (ordered_expansion unitPart ordered_unit (b+2)) t h
    · contradiction

theorem sorted_formal (b n : ℕ) : ∀ t ∈ formal b n, t.1.Pairwise (· ≤ ·) :=
  ordered_expansion (source b) (ordered_source b) n

/-! ## Reading off the coefficient -/

private theorem prod_vars (p : Multiset ℕ) :
    (p.map (X : ℕ → MvPolynomial ℕ ℤ)).prod = monomial p.toFinsupp 1 := by
  induction p using Multiset.induction_on with
  | empty => simp
  | cons k p ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add,
      map_add, Multiset.toFinsupp_singleton, X, monomial_mul, one_mul]

private theorem monomial_eq_key {p q : Part}
    (hp : p.Pairwise (· ≤ ·)) (hq : q.Pairwise (· ≤ ·)) :
    (p : Multiset ℕ).toFinsupp = (q : Multiset ℕ).toFinsupp ↔ p = q := by
  constructor
  · intro h
    have hperm := Multiset.coe_eq_coe.mp (Multiset.toFinsupp.injective h)
    exact hperm.eq_of_sorted (fun _ _ _ _ => le_antisymm) hp hq
  · rintro rfl
    rfl

private theorem coeff_ev (p : Part) (hp : p.Pairwise (· ≤ ·)) (ts : Terms) (hs : Ordered ts) :
    coeff (p : Multiset ℕ).toFinsupp (ev (X : ℕ → MvPolynomial ℕ ℤ) ts) = coef ts p := by
  induction ts with
  | nil => simp [ev, coef]
  | cons t ts ih =>
    have ht := hs t List.mem_cons_self
    have hi := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    have hprod := prod_vars (t.1 : Multiset ℕ)
    rw [Multiset.map_coe, Multiset.prod_coe] at hprod
    have hcast : (t.2 : MvPolynomial ℕ ℤ) = C t.2 := by
      simpa only [Int.cast_id] using (map_intCast (C : ℤ →+* MvPolynomial ℕ ℤ) t.2).symm
    unfold ev at hi ⊢
    unfold coef at hi ⊢
    simp only [List.map_cons, List.sum_cons, coeff_add, hi, hprod, hcast, C_mul_monomial,
      mul_one, coeff_monomial, monomial_eq_key ht hp]

private theorem coef_of_unsorted (p : Part) (hp : ¬ p.Pairwise (· ≤ ·))
    (ts : Terms) (hs : Ordered ts) : coef ts p = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hne : t.1 ≠ p := fun e => hp (e ▸ hs t List.mem_cons_self)
    have hi := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    unfold coef at hi ⊢
    simp only [List.map_cons, List.sum_cons, if_neg hne, hi, zero_add]

/-- Necessity, including the case of a key that is not sorted. -/
theorem coef_of_positive (a b : ℕ) (h : EPositive a b 2) (p : Part) :
    0 ≤ coef (formal b (a+b+3)) p := by
  have hs := sorted_formal b (a+b+3)
  by_cases hp : p.Pairwise (· ≤ ·)
  · obtain ⟨A,hA⟩ := symbolic_of_positive a b h
    rw [← coeff_ev p hp _ hs, hA, coeff_sum]
    apply Finset.sum_nonneg
    intro μ _
    rw [coeff_smul, prod_vars, coeff_monomial, nsmul_eq_mul]
    split
    · simp
    · simp
  · rw [coef_of_unsorted p hp _ hs]

/-- All list coefficients are nonnegative exactly when the spider is e-positive. -/
theorem positive_iff_coef (a b : ℕ) :
    EPositive a b 2 ↔ ∀ p, 0 ≤ coef (formal b (a+b+3)) p :=
  ⟨coef_of_positive a b, positive_of_coef a b⟩

/-- A single strictly negative coefficient rules out e-positivity. -/
theorem not_positive_of_neg (a b : ℕ) (p : Part) (h : coef (formal b (a+b+3)) p < 0) :
    ¬ EPositive a b 2 :=
  fun he => (not_lt_of_ge (coef_of_positive a b he p)) h

end
end Spider6053
