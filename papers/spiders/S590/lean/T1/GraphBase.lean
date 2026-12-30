import Spider6053.SpecPath
import Spider6053.NegTransfer

/-!
# The elementary expansion for arbitrary triples
The independence argument follows Spider6053.Converse. Its bounded-degree
substitution is applied separately to each of the paths in the spider formula
so no assumption on the final leg length is needed.
-/
namespace T1
open Spider Spider6053.Negative
open MvPolynomial

noncomputable section

def Valid (n : Nat) (ts : Terms) : Prop :=
  ∀ t ∈ ts, t.1.sum = n ∧ 0 ∉ t.1

theorem zero_free_ins (d : Nat) (hd : d ≠ 0) (p : Part) (hp : 0 ∉ p) :
    0 ∉ ins d p := by
  induction p with
  | nil => simpa [ins] using Ne.symm hd
  | cons a as ih =>
    have h : 0 ≠ a ∧ 0 ∉ as := by simpa using hp
    unfold ins
    split
    · simpa [hp] using Ne.symm hd
    · simp [h.1, ih h.2]

theorem sum_inserted (d : Nat) (p : Part) : (ins d p).sum = d + p.sum := by
  induction p with
  | nil => simp [ins]
  | cons a as ih =>
    unfold ins
    split
    · rfl
    · simp only [List.sum_cons, ih]
      omega

theorem valid_shift {ts : Terms} {m n d : Nat} (k : Int)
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

theorem valid_unit (n : Nat) : Valid n (unitPart n) := by
  intro t h
  obtain rfl := List.mem_singleton.mp h
  by_cases hn : n = 0
  · subst n
    simp [addPart]
  · simp [addPart, hn, ins, Ne.symm hn]

theorem valid_expansion (s : Nat → Terms) (hs : ∀ n, Valid n (s n))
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

private def vars (n : ℕ) (hn : 0 < n) (k : ℕ) : MvPolynomial (Fin n) ℤ :=
  X ⟨(k-1) % n, Nat.mod_lt _ hn⟩

variable {R : Type*} [CommRing R]

private theorem vars_map (n : ℕ) (hn : 0 < n) (e : ℕ → R)
    (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    aeval (fun i : Fin n => e (i.val+1)) (vars n hn k) = e k := by
  rw [vars, aeval_X]
  simp only [Nat.mod_eq_of_lt (show k-1 < n by omega), Nat.sub_add_cancel hk]

private theorem map_ev (n : ℕ) (hn : 0 < n) (e : ℕ → R) (k : ℕ) (hk : k ≤ n) (ts : Terms)
    (hw : ∀ t ∈ ts, t.1.sum = k ∧ 0 ∉ t.1) :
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
  · exact ((List.le_sum_of_mem hk).trans_eq hs).trans ‹_ ≤ n›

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

private theorem ev_unit (e : Nat → R) (h₀ : e 0 = 1) (k : Nat) :
    ev e (unitPart k) = e k := by
  by_cases h : k = 0 <;> simp [unitPart, ev, addPart, h, h₀, ins]

theorem ev_append (e : Nat → R) (ts us : Terms) :
    ev e (ts ++ us) = ev e ts + ev e us := by
  simp [ev]

theorem ev_flat_range (e : Nat → R) (f : Nat → Terms) (n : Nat) :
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

private theorem spec_var_nonneg (w : Witness) (d : ℕ) (m : Fin 3 →₀ ℕ) :
    0 ≤ coeff m (spec w d) := by
  unfold spec
  split_ifs <;> simp only [X, coeff_monomial, coeff_zero, coeff_one] <;>
    first | exact le_refl _ | split <;> decide

private theorem spec_prod_nonneg (w : Witness) (p : Multiset ℕ) (m : Fin 3 →₀ ℕ) :
    0 ≤ coeff m (p.map (spec w)).prod := by
  induction p using Multiset.induction_on generalizing m with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split <;> decide
  | cons k p ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, coeff_mul]
    apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg (spec_var_nonneg _ _ _) (ih _)

/-- The three-legged spider identity in terms of its path sequence. -/
def spiderExpr (p : ℕ → R) (a b c : ℕ) : R :=
  p (a+b+c+1) +
  ∑ i ∈ Finset.range c, p (i+1) * p (a+b+c+1-(i+1)) -
  ∑ i ∈ Finset.range c, p (b+i+1) * p (a+b+c+1-(b+i+1))

theorem spider_expr {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R)
    (a b c : ℕ) :
    spider x a b c = spiderExpr (path x) a b c := by
  induction c generalizing a with
  | zero => simp [spider_zero, spiderExpr]
  | succ c ih =>
    rw [sub_eq_iff_eq_add.mp (spider_step x a b c), ih]
    unfold spiderExpr
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
        show a+1+b+c+1 = a+b+(c+1)+1 by omega,
        show a+b+(c+1)+1-(c+1) = a+b+1 by omega,
        show a+b+(c+1)+1-(b+c+1) = a+1 by omega]
    ring

theorem eval_path {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → R) (n : ℕ) : ev (elem x) (pathTerms n) = path x n := by
  have h := congrFun (denom_expand (elem x) (elem_zero x) unitPart)
  have hu : ∀ j, ev (elem x) (unitPart j) = elem x j := ev_unit _ (elem_zero x)
  have ht (j : ℕ) : denom (elem x) (path x) j = elem x j := by
    cases j with
    | zero => simp [denom, elem_zero, path_zero]
    | succ j =>
      unfold denom
      rw [path_step]
      simp only [Nat.succ_sub_succ_eq_sub, add_sub_cancel_right]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := (h n).trans ((hu n).trans (ht n).symm)
    change denom (elem x) (fun i => ev (elem x) (pathTerms i)) n = _ at hn
    unfold denom at hn
    have he : (∑ j ∈ Finset.range n, (j : R) * elem x (j+1) * ev (elem x) (pathTerms (n-(j+1)))) =
      ∑ j ∈ Finset.range n, (j : R) * elem x (j+1) * path x (n-(j+1)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have := Finset.mem_range.mp hj
      rw [ih (n-(j+1)) (by omega)]
    rw [he] at hn
    exact sub_left_injective hn

private theorem map_spider (n : ℕ) (hn : 0 < n) (e : ℕ → R)
    (a b c : ℕ) (h : a+b+c+1 = n) :
    aeval (fun i : Fin n => e (i.val+1))
      (spiderExpr (fun k => ev (vars n hn) (pathTerms k)) a b c) =
        spiderExpr (fun k => ev e (pathTerms k)) a b c := by
  have hmap (k : ℕ) (hk : k ≤ n) :
      aeval (fun i : Fin n => e (i.val+1)) (ev (vars n hn) (pathTerms k)) =
      ev e (pathTerms k) :=
    map_ev n hn e k hk _ (valid_expansion unitPart valid_unit k)
  unfold spiderExpr
  rw [map_sub, map_add, map_sum, map_sum, hmap _ (by omega)]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [map_mul, hmap _ (by omega), hmap _ (by omega)]
  · apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [map_mul, hmap _ (by omega), hmap _ (by omega)]

theorem graph_nonneg {a b c : ℕ} (he : EPositive a b c)
    (w : Witness) (m : Fin 3 →₀ ℕ) :
    0 ≤ coeff m (spiderExpr (P w) a b c) := by
  obtain ⟨A,hA⟩ := he
  let n := a+b+c+1
  have hn : 0 < n := by omega
  have heq : spiderExpr (fun k => ev (vars n hn) (pathTerms k)) a b c =
      ∑ μ, A μ • (μ.parts.map (vars n hn)).prod := by
    apply esymmAlgHom_fin_injective ℤ (le_refl n)
    apply Subtype.ext
    rw [esymmAlgHom_apply, esymmAlgHom_apply, map_spider _ _ _ _ _ _ rfl, map_expansion]
    change spiderExpr (fun k => ev (elem (X : Fin n → MvPolynomial (Fin n) ℤ)) (pathTerms k)) a b c = _
    simp only [eval_path, ← spider_expr, ← chromatic_eq_spider]
    exact hA n
  have hx := congrArg (aeval (fun i : Fin n => spec w (i.val+1))) heq
  rw [map_spider _ _ _ _ _ _ rfl, map_expansion] at hx
  unfold P
  rw [hx, coeff_sum]
  apply Finset.sum_nonneg
  intro μ _
  rw [coeff_smul, nsmul_eq_mul]
  exact mul_nonneg (Int.natCast_nonneg _) (spec_prod_nonneg _ _ _)

/-- The power-series recurrence uses only positivity and increasing sizes.
For the census we must allow 2 as the smallest part, since now all positive
products in the spider formula are retained. -/
def WellSized (w : Witness) : Prop :=
  0 < w.h ∧ w.h < w.k ∧ (w.z = 0 ∨ w.k < w.t)

private theorem denom_P (w : Witness) : denom (spec w) (P w) = spec w := by
  have h0 : spec w 0 = 1 := by simp [spec]
  unfold P pathTerms
  rw [denom_expand _ h0]
  exact funext (ev_unit _ h0)

private theorem third_gt (w : Witness) (hw : WellSized w) : w.k < third w := by
  have := hw.2.2
  unfold third
  split <;> omega

/-- The specialized denominator has exactly three active terms. -/
theorem P_step_pos (w : Witness) (hw : WellSized w) (n : Nat) :
    P w n = spec w n +
      (if w.h ≤ n then ((w.h-1 : Nat) : MvPolynomial (Fin 3) ℤ) * (X 0 * P w (n-w.h)) else 0) +
      (if w.k ≤ n then ((w.k-1 : Nat) : MvPolynomial (Fin 3) ℤ) * (X 1 * P w (n-w.k)) else 0) +
      (if third w ≤ n then ((third w-1 : Nat) : MvPolynomial (Fin 3) ℤ) *
        (X 2 * P w (n-third w)) else 0) := by
  have ht := third_gt w hw
  have hk := hw.2.1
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

end
end T1
