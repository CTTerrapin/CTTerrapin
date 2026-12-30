import T1.GraphBase
import Groups.Label
import Groups.Average

/-!
# From labelled cuts to all finite alphabets

C. T. Terrapin. The elementary variables are indexed by natural numbers.
We first control every monomial in the support. A single list of partitions
then gives the chromatic symmetric function for every palette.
-/
namespace NewSpider
open Spider T1 G45 MvPolynomial

noncomputable section

private theorem path_valid {M : List ℕ} {n : ℕ} (h : D M (labP n) ≠ 0) :
    M.sum = n ∧ 0 ∉ M := by
  refine ⟨by_contra fun h' => h (D_labP_off h'), ?_⟩
  intro hzero
  apply h
  have hz : ∀ t : Part × ℤ, coeff (M : Multiset ℕ).toFinsupp
      ((t.2 : Poly) * (t.1.map labE).prod) = 0 := by
    intro t
    rw [ev_term]
    exact if_neg fun hp => by
      have := hp.mem_iff.mpr hzero
      simp at this
  suffices he : ∀ ts : Terms, coeff (M : Multiset ℕ).toFinsupp (ev labE ts) = 0 by
    rw [D,labP,he,Int.cast_zero,zero_mul]
  intro ts
  induction ts with
  | nil => simp [ev]
  | cons t ts ih =>
    rw [show ev labE (t::ts) = (t.2:Poly) * (t.1.map labE).prod + ev labE ts by rfl,
      coeff_add,hz,ih,add_zero]

private theorem pair_valid {M : List ℕ} {s t : ℕ}
    (h : D M (labP s * labP t) ≠ 0) :
    M.sum = s + t ∧ 0 ∉ M := by
  by_contra hn
  apply h
  rw [D_mul]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  by_cases he : D q.1 (labP s) = 0
  · rw [he,zero_mul]
  by_cases hf : D q.2 (labP t) = 0
  · rw [hf,mul_zero]
  obtain ⟨h₁,h₂⟩ := path_valid he
  obtain ⟨h₃,h₄⟩ := path_valid hf
  have hp := cuts_perm hq
  exact (hn ⟨by rw [← hp.sum_eq,List.sum_append,h₁,h₃],
    fun h0 => by simpa [h₂,h₄] using hp.mem_iff.mpr h0⟩).elim

private theorem valid {M : List ℕ} {a b c : ℕ}
    (h : D M (spiderExpr labP a b c) ≠ 0) :
    M.sum = a+b+c+1 ∧ 0 ∉ M := by
  by_contra hn
  have h0 : D M (labP (a+b+c+1)) = 0 := by_contra fun e => hn (path_valid e)
  have hp (j : ℕ) (hj : j ≤ a+b+c+1) : D M (labP j * labP (a+b+c+1-j)) = 0 := by
    by_contra he
    have ht := pair_valid he
    rw [Nat.add_sub_of_le hj] at ht
    exact hn ht
  apply h
  rw [spiderExpr, D_sub, D_add, D_sum, D_sum, h0, Finset.sum_eq_zero,
      Finset.sum_eq_zero,add_zero,sub_zero]
  all_goals
    intro i hi
    have := Finset.mem_range.mp hi
    apply hp
    omega

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

omit [DecidableEq ι] in
private theorem evaluate (x : ι → R) (k : ℕ) :
    aeval (elem x) (labE k) = elem x k := by
  by_cases hk : k = 0
  · rw [labE,if_pos hk,map_one,hk,elem_zero]
  · rw [labE,if_neg hk,aeval_X]

private theorem evaluatePath (x : ι → R) (n : ℕ) :
    aeval (elem x) (labP n) = path x n := by
  rw [← T1.eval_path,labP,ev,ev,map_list_sum,List.map_map]
  simp only [Function.comp_def,map_mul,map_intCast,map_list_prod,List.map_map,evaluate]

private def listOf (v : ℕ →₀ ℕ) := (Finsupp.toMultiset v).toList

private theorem parts_list (v : ℕ →₀ ℕ) :
    (listOf v : Multiset ℕ).toFinsupp = v := by
  rw [listOf, Multiset.coe_toList,Finsupp.toMultiset_toFinsupp]

private def copies (p : Poly) (v : ℕ →₀ ℕ) :=
  List.replicate (coeff v p).toNat (listOf v)

omit [DecidableEq ι] in
private theorem copy_eval (x : ι → R) (p : Poly) (v : ℕ →₀ ℕ)
    (h : 0 ∉ listOf v) (h' : 0 ≤ coeff v p) :
    ((copies p v).map fun q => (q.map (elem x)).prod).sum =
      aeval (elem x) (monomial v (coeff v p)) := by
  have hf : ((listOf v).map labE).prod = monomial v 1 := by
    rw [prod_labE,List.filter_eq_self.mpr _,parts_list]
    intro d hd
    simp
    rintro rfl
    contradiction
  have he : monomial v (coeff v p) = ((coeff v p : ℤ) : Poly) * ((listOf v).map labE).prod := by
    rw [hf,show ((coeff v p : ℤ) : Poly) = C (coeff v p) by
      simpa only [Int.cast_id] using (map_intCast (C : ℤ →+* Poly) (coeff v p)).symm,
      C_mul_monomial,mul_one]
  rw [he,map_mul,map_intCast,map_list_prod,List.map_map,copies,List.map_replicate,
      List.sum_replicate,nsmul_eq_mul,← Int.cast_natCast,Int.toNat_of_nonneg h']
  simp only [Function.comp_def, evaluate]

/-- Coefficient sufficiency using any order of the labelled parts. -/
theorem from_derivatives (a b c : ℕ)
    (h : ∀ M : List ℕ, M.sum = a+b+c+1 → 0 ∉ M →
       0 ≤ D M (spiderExpr labP a b c)) : EPositive a b c := by
  let p := spiderExpr labP a b c
  have hs (v : ℕ →₀ ℕ) (hv : v ∈ p.support) :
      (listOf v).sum = a+b+c+1 ∧ 0 ∉ listOf v ∧ 0 ≤ coeff v p := by
    have hm := mult_pos (listOf v)
    have hn : D (listOf v) p ≠ 0 := by
      rw [D,parts_list]
      exact mul_ne_zero (by exact_mod_cast mem_support_iff.mp hv) hm.ne'
    obtain ⟨hw,hz⟩ := valid hn
    have ht : 0 ≤ D (listOf v) p := h _ hw hz
    rw [D,parts_list] at ht
    exact ⟨hw,hz,by exact_mod_cast nonneg_of_mul_nonneg_left ht hm⟩
  apply to_polynomial
  refine ⟨p.support.toList.flatMap (copies p), ?_, ?_⟩
  · intro q hq
    obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp hq
    rw [(List.mem_replicate.mp hq).2]
    have ht := hs v (Finset.mem_toList.mp hv)
    exact ⟨ht.1,ht.2.1⟩
  intro ι _ _ R _ x
  have he : chromatic x a b c = aeval (elem x) p := by
    rw [chromatic_eq_spider,spider_expr]
    simp only [p,spiderExpr,map_sub,map_add,map_sum,map_mul,evaluatePath]
  rw [he]
  conv => lhs; rw [p.as_sum,map_sum]
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, ← List.sum_toFinset _ p.support.nodup_toList,
      Finset.toList_toFinset]
  exact Finset.sum_congr rfl fun v hv =>
    (copy_eval x _ _ (hs v hv).2.1 (hs v hv).2.2).symm

theorem units {p : List ℕ} (hp : 0 ∉ p) :
    ∃ r M, (∀ d ∈ M, 2 ≤ d) ∧ p.Perm (List.replicate r 1 ++ M) := by
  induction p with
  | nil => exact ⟨0,[],by simp,.refl _⟩
  | cons a p ih =>
    simp only [List.mem_cons,not_or] at hp
    obtain ⟨r,M,hM,he⟩ := ih hp.2
    by_cases h : a = 1
    · subst a
      exact ⟨r+1,M,hM,by rw [List.replicate_succ,List.cons_append]; exact he.cons 1⟩
    · exact ⟨r,a::M,by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · omega
        · exact hM d hd, (he.cons a).trans List.perm_middle.symm⟩

/-- The three cases in the proof, in labelled units. -/
def balance (p : List ℕ) : ℚ :=
  pathD p + cut 1 p + cut 2 p + cut 3 p - cut 577 p - cut 578 p - cut 579 p

theorem from_cuts (h : ∀ r (M : List ℕ), (∀ d ∈ M, 2 ≤ d) → M.sum + r = 1170 →
    0 ≤ balance (List.replicate r 1 ++ M)) : EPositive 590 576 3 := by
  apply from_derivatives
  intro p hw hz
  obtain ⟨r,M,hM,he⟩ := units hz
  let q := List.replicate r 1 ++ M
  have hq : q.sum = 1170 := he.sum_eq.symm.trans hw
  have hm : M.sum + r = 1170 := by
    simpa [q,List.sum_replicate,add_comm] using hq
  have hp : 0 ≤ D q (spiderExpr labP 590 576 3) := by
    rw [spiderExpr,D_sub,D_add,D_sum,D_sum]
    change 0 ≤ D q (labP 1170) +
      (∑ i ∈ Finset.range 3, D q (labP (i+1) * labP (1170-(i+1)))) -
      ∑ i ∈ Finset.range 3, D q (labP (576+i+1) * labP (1170-(576+i+1)))
    simp only [D_pair q 1170 _ hq, Finset.sum_range_succ, Finset.sum_range_zero,zero_add]
    have hc : 0 ≤ balance q := h r M hM hm
    rw [balance,pathD,hq] at hc
    change 0 ≤ D q (labP 1170) + (cut 1 q + cut 2 q + cut 3 q) -
      (cut 577 q + cut 578 q + cut 579 q)
    linarith only [hc]
  have ev : (p : Multiset ℕ) = (q : Multiset ℕ) := Multiset.coe_eq_coe.mpr he
  rw [D] at hp
  rw [D,ev]
  exact mul_nonneg (nonneg_of_mul_nonneg_left hp (mult_pos q)) (mult_pos p).le

end
end NewSpider
