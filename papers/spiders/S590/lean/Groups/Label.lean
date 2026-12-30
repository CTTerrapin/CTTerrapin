import Groups.LabelDefs

/-!
The labelled elementary coefficient is the derivative evaluated at zero,
once for every occurrence of a label. The product rule accounts for every
labelled subset even when multiple labels have the same size.
-/
namespace G45
open Spider hiding formal
open Spider6053
open MvPolynomial

noncomputable section

private def der (d : ℕ) (p : Poly) : Poly :=
  ∑ m ∈ p.support, monomial (m - Finsupp.single d 1) ((m d : ℤ) * coeff m p)

private theorem coeff_der (d : ℕ) (p : Poly) (m : ℕ →₀ ℕ) :
    coeff m (der d p) = ((m d : ℤ) + 1) * coeff (m + Finsupp.single d 1) p := by
  rw [der, coeff_sum]
  have h (u : ℕ →₀ ℕ) (hu : u ≠ m + Finsupp.single d 1) :
      coeff m (monomial (u - Finsupp.single d 1) ((u d : ℤ) * coeff u p)) = 0 := by
    rw [coeff_monomial]
    split
    · next he =>
      by_cases hz : u d = 0
      · simp [hz]
      · have hl : Finsupp.single d 1 ≤ u := Finsupp.single_le_iff.mpr (by omega)
        exact False.elim (hu (by rw [← he, tsub_add_cancel_of_le hl]))
    · rfl
  by_cases hh : m + Finsupp.single d 1 ∈ p.support
  · rw [Finset.sum_eq_single_of_mem (m + Finsupp.single d 1) hh (fun u _ hu => h u hu)]
    simp [coeff_monomial]
  · rw [Finset.sum_eq_zero (fun u hu => h u (by rintro rfl; contradiction))]
    simp [not_ne_iff.mp (mt mem_support_iff.mpr hh)]

private theorem der_add (d : ℕ) (p q : Poly) :
    der d (p+q) = der d p + der d q := by
  apply MvPolynomial.ext
  intro m
  simp [coeff_der,mul_add]

private theorem der_C (d : ℕ) (a : ℤ) : der d (C a) = 0 := by
  apply MvPolynomial.ext
  intro m
  have h : 0 ≠ m + Finsupp.single d 1 := by
    intro he
    have := DFunLike.congr_fun he d
    simp at this
  rw [coeff_der,coeff_C,if_neg h,mul_zero,coeff_zero]

private theorem der_C_mul (d : ℕ) (a : ℤ) (q : Poly) :
    der d (C a * q) = C a * der d q := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_der, coeff_C_mul]
  ring

private theorem der_mul_X (d k : ℕ) (p : Poly) :
    der d (p * X k) = der d p * X k + (if d = k then p else 0) := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_der, coeff_add]
  by_cases e : d = k
  · subst k
    rw [if_pos rfl,coeff_mul_X,coeff_mul_X']
    by_cases hm : d ∈ m.support
    · have hd := Finsupp.mem_support_iff.mp hm
      have hl : Finsupp.single d 1 ≤ m := Finsupp.single_le_iff.mpr (by omega)
      rw [if_pos hm, coeff_der, tsub_add_cancel_of_le hl,Finsupp.tsub_apply,
        Finsupp.single_eq_same,Nat.cast_sub (by omega),Nat.cast_one]
      ring
    · have hd := not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hm)
      simp [hm,hd]
  · have hk : k ∈ (m + Finsupp.single d 1).support ↔ k ∈ m.support := by
      simp [Finsupp.mem_support_iff, Finsupp.single_apply, e]
    rw [if_neg e, coeff_zero, add_zero, coeff_mul_X', coeff_mul_X', if_congr hk rfl rfl]
    split
    · next hm =>
      have hd := Finsupp.mem_support_iff.mp hm
      have hl : Finsupp.single k 1 ≤ m := Finsupp.single_le_iff.mpr (by omega)
      rw [add_comm m,add_tsub_assoc_of_le hl, add_comm (Finsupp.single d 1), coeff_der,
         Finsupp.tsub_apply,Finsupp.single_eq_of_ne (Ne.symm e),Nat.sub_zero]
    · simp

private theorem der_mul (d : ℕ) (p q : Poly) :
    der d (p*q) = der d p * q + p * der d q := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [der_C_mul, der_C, zero_mul, zero_add]
  | add a b ha hb =>
    rw [add_mul,der_add,der_add,ha,hb]
    ring
  | mul_X a k ha =>
    rw [mul_right_comm a (X k) q, der_mul_X,ha,der_mul_X]
    split <;> ring

private theorem D_cons (d : ℕ) (M : List ℕ) (p : Poly) : D (d::M) p = D M (der d p) := by
  have hm : ((d :: M : List ℕ) : Multiset ℕ).toFinsupp =
      (M : Multiset ℕ).toFinsupp + Finsupp.single d 1 := by
    change (d ::ₘ (M : Multiset ℕ)).toFinsupp = _
    rw [← Multiset.singleton_add, map_add,Multiset.toFinsupp_singleton, add_comm]
  rw [D, D,hm,coeff_der, mult,Multiset.toFinsupp_apply]
  push_cast
  simp
  ring

theorem D_add (M : List ℕ) (p q : Poly) :
    D M (p+q) = D M p + D M q := by simp [D,add_mul]
theorem D_sub (M : List ℕ) (p q : Poly) :
    D M (p-q) = D M p - D M q := by simp [D,sub_mul]

theorem D_mul (M : List ℕ) (p q : Poly) :
    D M (p*q) = ((cuts M).map fun c => D c.1 p * D c.2 q).sum := by
  induction M generalizing p q with
  | nil => simp [D, mult,cuts,← constantCoeff_eq]
  | cons d M ih =>
    rw [D_cons,der_mul,D_add,ih,ih]
    simp only [cuts,List.map_append,List.sum_append,List.map_map,Function.comp_def,D_cons]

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

theorem labP_eq (n : ℕ) :
    labP n = labE n + ∑ j ∈ Finset.range n, (j : Poly) * labE (j+1) * labP (n-(j+1)) := by
  have h₀ : labE 0 = 1 := if_pos rfl
  have eq := congrFun (denom_expand labE h₀ unitPart) n
  rw [ev_unit _ h₀] at eq
  exact sub_eq_iff_eq_add.mp eq

theorem split_info {M : List ℕ} (c : List ℕ × List ℕ) (hc : c ∈ cuts M) :
    c.1.sum + c.2.sum = M.sum ∧ (0 ∉ M → 0 ∉ c.1 ∧ 0 ∉ c.2) := by
  induction M generalizing c with
  | nil =>
    obtain rfl := List.mem_singleton.mp hc
    simp
  | cons d M ih =>
    rw [cuts] at hc
    rcases List.mem_append.mp hc with h | h <;>
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h <;>
      obtain ⟨hs,hz⟩ := ih q hq <;>
      simp only [List.sum_cons,List.mem_cons] <;>
      refine ⟨by omega, fun h => ?_⟩ <;> specialize hz (fun hx => h (Or.inr hx)) <;> tauto

private theorem D_X (M : List ℕ) (k : ℕ) :
    D M (X k) = if M = [k] then 1 else 0 := by
  have he : Finsupp.single k 1 = (M : Multiset ℕ).toFinsupp ↔ M = [k] := by
    rw [← Multiset.toFinsupp_singleton, eq_comm, Multiset.toFinsupp.injective.eq_iff]
    exact Multiset.coe_eq_coe.trans List.perm_singleton
  rw [D,X,coeff_monomial]
  simp only [he]
  split
  · next h => subst M; simp [mult]
  · simp

private theorem D_one (M : List ℕ) : D M 1 = if M = [] then 1 else 0 := by
  have he : 0 = (M : Multiset ℕ).toFinsupp ↔ M = [] := by
    rw [← map_zero Multiset.toFinsupp, eq_comm, Multiset.toFinsupp.injective.eq_iff]
    simp
  rw [D,coeff_one]
  simp only [he]
  split
  · next h => subst M; simp [mult]
  · simp

theorem D_sum (M : List ℕ) (n : ℕ) (f : ℕ → Poly) :
    D M (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range n, D M (f i) := by
  simp only [D,coeff_sum,Int.cast_sum, Finset.sum_mul]

private theorem D_nat_mul (M : List ℕ) (j : ℕ) (p : Poly) :
    D M (j*p) = (j:ℚ) * D M p := by
  have h : (j : Poly) = C (j:ℤ) := by simp
  rw [h,D,coeff_C_mul, D,Int.cast_mul,Int.cast_natCast,mul_assoc]

private theorem D_labE (M : List ℕ) (hz : 0 ∉ M) :
    D M (labE M.sum) = if M.length ≤ 1 then 1 else 0 := by
  cases M with
  | nil => simp [labE,D_one]
  | cons a l =>
    have ha : a ≠ 0 := by intro h; subst a; exact hz List.mem_cons_self
    rw [labE,if_neg (by rw [List.sum_cons]; omega),D_X]
    cases l <;> simp

private theorem exchange (n : ℕ) (l : List α) (f : ℕ → α → ℚ) :
    (∑ j ∈ Finset.range n, (l.map (f j)).sum) =
      (l.map (fun c => ∑ j ∈ Finset.range n, f j c)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]

private theorem one_split (L R : List ℕ) (n : ℕ) (hz : 0 ∉ L) (he : L.sum + R.sum = n) :
    (∑ j ∈ Finset.range n, (j:ℚ) * (D L (labE (j+1)) * D R (labP (n-(j+1))))) =
      if L.length = 1 then (L.sum - (1:ℚ)) * pathD R else 0 := by
  simp only [labE,Nat.succ_ne_zero,if_false,D_X]
  by_cases h : L.length = 1
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h
    have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; subst a; simp at hz)
    simp only [List.sum_singleton] at he
    have ham : a - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem (a-1) ham]
    · rw [Nat.sub_add_cancel ha, if_pos rfl, one_mul, if_pos h, List.sum_singleton,
        show n-a = R.sum by omega,Nat.cast_sub ha, Nat.cast_one,pathD]
    · intro j _ hj
      have hj' : [a] ≠ [j+1] := by simp; omega
      rw [if_neg hj',zero_mul,mul_zero]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j _
    have hj : L ≠ [j+1] := by rintro rfl; simp at h
    rw [if_neg hj,zero_mul,mul_zero]

theorem pathD_step (M : List ℕ) (h : 0 ∉ M) :
    pathD M = (if M.length ≤ 1 then 1 else 0) +
      ((cuts M).map fun q => if q.1.length = 1 then ((q.1.sum:ℚ)-1) * pathD q.2 else 0).sum := by
  rw [pathD,labP_eq,D_add,D_labE M h,D_sum]
  simp only [mul_assoc, D_nat_mul]
  simp only [D_mul, ← List.sum_map_mul_left]
  rw [exchange]
  congr 2
  apply List.map_congr_left
  intro q hq
  obtain ⟨he,hz⟩ := split_info q hq
  exact one_split _ _ _ (hz h).1 he

theorem prod_labE (p : List ℕ) :
    (p.map labE).prod =
      monomial ((p.filter (· != 0) : List ℕ) : Multiset ℕ).toFinsupp (1 : ℤ) := by
  induction p with
  | nil => simp
  | cons k p ih =>
    by_cases hk : k = 0
    · subst k
      simp [labE] at ih ⊢
      exact ih
    · rw [List.map_cons,List.prod_cons, ih, List.filter_cons_of_pos (by simp [hk]),
          show labE k = X k from if_neg hk]
      have he : ((k::(p.filter (· != 0)) : List ℕ) : Multiset ℕ) =
          {k} + ((p.filter (· != 0) : List ℕ) : Multiset ℕ) :=
        by rw [Multiset.singleton_add]; rfl
      rw [he,map_add, Multiset.toFinsupp_singleton, X, monomial_mul,one_mul]

private theorem sum_filter (p : List ℕ) : (p.filter (· != 0)).sum = p.sum := by
  induction p with
  | nil => rfl
  | cons k p ih => by_cases hk : k = 0 <;> simp [hk,ih]

theorem ev_term (t : Part × ℤ) (M : List ℕ) :
    coeff (M : Multiset ℕ).toFinsupp ((t.2 : Poly) * (t.1.map labE).prod) =
      if (t.1.filter (· != 0)).Perm M then t.2 else 0 := by
  classical
  have hcast : (t.2 : Poly) = C t.2 := by
    simpa only [Int.cast_id] using (map_intCast (C : ℤ →+* Poly) t.2).symm
  rw [hcast, prod_labE, C_mul_monomial, mul_one, coeff_monomial]
  simp only [Multiset.toFinsupp.injective.eq_iff, Multiset.coe_eq_coe]

theorem D_labP_off {M : List ℕ} {n : ℕ} (h : M.sum ≠ n) :
    D M (labP n) = 0 := by
  have aux (ts : Terms) (hs : ∀ t ∈ ts, t.1.sum = n) :
      coeff (M : Multiset ℕ).toFinsupp (ev labE ts) = 0 := by
    induction ts with
    | nil => simp [ev]
    | cons t ts ih =>
      have he : ¬ (t.1.filter (· != 0)).Perm M := by
        intro hp
        exact h (hp.sum_eq.symm.trans ((sum_filter _).trans (hs t List.mem_cons_self)))
      specialize ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
      rw [show ev labE (t::ts) = (t.2 : Poly) * (t.1.map labE).prod + ev labE ts by rfl,
          coeff_add, ih, ev_term, if_neg he,add_zero]
  rw [D,labP,aux _ (fun t ht => (path_support n _ ht).1),Int.cast_zero,zero_mul]

theorem D_pair (M : List ℕ) (n s : ℕ) (h : M.sum = n) :
    D M (labP s * labP (n-s)) = cut s M := by
  rw [D_mul,cut]
  congr 1
  apply List.map_congr_left
  intro c hc
  by_cases e : c.1.sum = s
  · have ht := (split_info c hc).1
    rw [if_pos e,pathD,pathD,e,show c.2.sum = n-s by omega]
  · rw [if_neg e,D_labP_off e,zero_mul]

private theorem lab_coef (b n : ℕ) (p M : List ℕ) (hp : p.Perm M)
    (hn : coef (formal b n) p < 0) :
    coeff (M : Multiset ℕ).toFinsupp (ev labE (formal b n)) = coef (formal b n) p := by
  have occ : ∃ t ∈ formal b n, t.1 = p := by
    by_contra! he
    have hz : coef (formal b n) p = 0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
      rw [if_neg (he t ht)]
    omega
  obtain ⟨t,ht,he⟩ := occ
  have hs : p.Pairwise (· ≤ ·) := he ▸ sorted_formal b n t ht
  suffices aux : ∀ ts : Terms, (∀ t ∈ ts, t ∈ formal b n) →
      coeff (M : Multiset ℕ).toFinsupp (ev labE ts) = coef ts p from aux _ (fun _ h => h)
  intro ts
  induction ts with
  | nil => intro; simp [ev,coef]
  | cons t ts ih =>
    intro h
    have h₁ := h t List.mem_cons_self
    have ht := sorted_formal b n t h₁
    have hz := (Spider6053.wf_formal b n t h₁).2
    have hfilter : t.1.filter (· != 0) = t.1 :=
      List.filter_eq_self.mpr (by intro d hd; simp; rintro rfl; exact hz hd)
    have heq : t.1.Perm M ↔ t.1 = p := by
      constructor
      · intro ht'
        exact (ht'.trans hp.symm).eq_of_sorted (fun _ _ _ _ => le_antisymm) ht hs
      · intro he'
        rw [he']
        exact hp
    rw [show ev labE (t::ts) = (t.2 : Poly) * (t.1.map labE).prod + ev labE ts by rfl,
      coeff_add, ev_term, hfilter, ih (fun a ha => h a (List.mem_cons_of_mem _ ha)), coef_cons]
    simp only [heq]

theorem mult_pos (M : List ℕ) : 0 < mult M := by
  induction M with
  | nil => simp [mult]
  | cons a M ih => rw [mult]; positivity

theorem labelled_negative {b n : ℕ} {p M : List ℕ} (hb : 2 ≤ b) (hbig : b+2 < n)
    (h : M.sum = n) (_hM : 0 ∉ M) (hp : p.Perm M) (hn : coef (formal b n) p < 0) :
    pathD M + cut 1 M + cut 2 M - cut (b+1) M - cut (b+2) M < 0 := by
  have hneg : D M (ev labE (formal b n)) < 0 := by
    rw [D,lab_coef b n p M hp hn]
    exact mul_neg_of_neg_of_pos (by exact_mod_cast hn) (mult_pos _)
  let a := n-b-3
  have step (k : ℕ) : labP (k+1) = labE (k+1) + ∑ j ∈ Finset.range (k+1),
      (j : Poly) * labE (j+1) * labP (k-j) := by
    simpa only [Nat.add_sub_add_right] using labP_eq (k+1)
  have h0 : labP 0 = 1 := by rw [labP_eq]; simp [labE]
  have h₀ : labE 0 = 1 := if_pos rfl
  have he := ev_formal_general a b labE labP h₀ h0 step
  have he' : a+b+3 = n := by unfold a; omega
  rw [he', show a+b+2 = n-1 by omega, show a+b+1 = n-2 by omega,
      show a+2 = n-(b+1) by omega, show a+1 = n-(b+2) by omega] at he
  rw [he,D_sub,D_sub,D_add,D_add,D_pair M n 1 h,D_pair M n 2 h,
      D_pair M n (b+1) h,D_pair M n (b+2) h] at hneg
  rw [pathD,h]
  exact hneg

end
end G45
