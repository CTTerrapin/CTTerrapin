import T1.GraphBase

/-!
# Complete expansion for the two small positive triples with shortest leg above two

Generate all path coefficients through the required order using a table.
Combine them by the general spider identity. Collection by list of elementary
indices preserves evaluation, and the final test requires nonnegative integer
coefficients and the correct homogeneous weight.
-/
namespace T1
namespace Tiny
open Spider
variable {R : Type*} [CommRing R]

private abbrev Totals := Std.HashMap Part ℤ

private def accumulate (m : Totals) (t : Part × ℤ) : Totals :=
  m.insert t.1 (m.getD t.1 0 + t.2)

private theorem accumulated (ts : Terms) (p : Part) (m : Totals) :
    (ts.foldl accumulate m).getD p 0 = m.getD p 0 + coef ts p := by
  induction ts generalizing m with
  | nil => simp [coef]
  | cons t ts ih =>
    rw [List.foldl_cons, ih, accumulate, Std.HashMap.getD_insert]
    by_cases h : t.1 = p
    · simp [h, coef, add_assoc]
    · simp [h, coef]

private theorem collect_ev (e : Nat → R)
    (s : Finset Part) (ts : Terms) (hs : ∀ t ∈ ts, t.1 ∈ s) :
    ev e ts = ∑ p ∈ s, (coef ts p : R) * (p.map e).prod := by
  induction ts with
  | nil => simp [ev, coef]
  | cons t ts ih =>
    have ht := hs t List.mem_cons_self
    have htail := ih (fun a h => hs a (List.mem_cons_of_mem _ h))
    have aux (p : Part) :
        (coef (t :: ts) p : R) * (p.map e).prod =
        (if t.1 = p then (t.2 : R) * (p.map e).prod else 0)
        + (coef ts p : R) * (p.map e).prod := by
      by_cases h : t.1 = p <;> simp [coef, h, add_mul]
    simp only [aux, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos ht, ← htail]
    simp only [ev, List.map_cons, List.sum_cons]

private theorem supported (ts : Terms) (p : Part) (m : Totals) :
    p ∈ ts.foldl accumulate m ↔ p ∈ m ∨ p ∈ ts.map Prod.fst := by
  induction ts generalizing m with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, ih]
    simp only [accumulate, Std.HashMap.mem_insert, beq_iff_eq, List.map_cons, List.mem_cons]
    rw [eq_comm (a := t.1)]
    tauto

private def collect (ts : Terms) : Terms :=
  let m := ts.foldl accumulate (∅ : Totals)
  m.keys.map fun p => (p, m.getD p 0)

private theorem ev_collect (e : ℕ → R) (ts : Terms) : ev e (collect ts) = ev e ts := by
  let m := ts.foldl accumulate (∅ : Totals)
  have hs : ∀ t ∈ ts, t.1 ∈ m.keys.toFinset := by
    intro t ht
    rw [List.mem_toFinset, Std.HashMap.mem_keys]
    exact (supported ts t.1 ∅).mpr (Or.inr (List.mem_map.mpr ⟨t,ht,rfl⟩))
  have hc (p : Part) : m.getD p 0 = coef ts p := by
    simp [m, accumulated]
  have hn : m.keys.Nodup := by
    simpa [List.Nodup] using (Std.HashMap.distinct_keys (m := m))
  rw [collect_ev e _ ts hs, List.sum_toFinset _ hn]
  change ev e (m.keys.map fun p => (p, m.getD p 0)) = _
  simp only [ev,List.map_map,Function.comp_def,hc]

private def atPath (ps : List Terms) (j : ℕ) := ps[j]?.getD []

/-- Paths from order zero through n, with equal terms collected at each step. -/
private def paths : ℕ → List Terms
  | 0 => [unitPart 0]
  | n+1 =>
    let ps := paths n
    ps ++ [collect (unitPart (n+1) ++
      (List.range (n+1)).flatMap fun j => shift (j+1) j (atPath ps (n-j)))]

private theorem path_length (n : ℕ) : (paths n).length = n+1 := by
  induction n <;> simp_all [paths]

private theorem ev_path {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R)
    (n j : ℕ) (hj : j ≤ n) : ev (elem x) (atPath (paths n) j) = path x j := by
  induction n generalizing j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp [atPath, paths, unitPart, ev, addPart, path_zero]
  | succ n ih =>
    rw [paths]
    rcases Nat.eq_or_lt_of_le hj with rfl|h
    · rw [atPath]
      rw [List.getElem?_append_right (by rw [path_length]), path_length,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [ev_collect, ev_append, ev_flat_range, path_step]
      congr 1
      · simp [unitPart, ev, addPart, ins]
      · apply Finset.sum_congr rfl
        intro i _
        rw [ev_shift _ (elem_zero x), Int.cast_natCast]
        rw [ih _ (Nat.sub_le n i)]
    · rw [atPath,List.getElem?_append_left (by rw [path_length]; exact h)]
      exact ih _ (Nat.le_of_lt_succ h)

private def attach (p : Part) (k : ℤ) (ts : Terms) : Terms :=
  match p with
  | [] => shift 0 k ts
  | d::ds => shift d 1 (attach ds k ts)

private theorem ev_attach (e : ℕ → R) (h₀ : e 0 = 1) (p : Part) (k : ℤ) (ts : Terms) :
    ev e (attach p k ts) = (k:R) * (p.map e).prod * ev e ts := by
  induction p with
  | nil => simp [attach, ev_shift e h₀, h₀]
  | cons d ds ih =>
    rw [attach, ev_shift e h₀, ih, List.map_cons, List.prod_cons, Int.cast_one]
    ring

private def mulTerms (t u : Terms) : Terms :=
  t.flatMap (fun a => attach a.1 a.2 u)

private theorem ev_mulTerms (e : ℕ → R) (h₀ : e 0 = 1) (t u : Terms) :
    ev e (mulTerms t u) = ev e t * ev e u := by
  induction t with
  | nil => simp [mulTerms, ev]
  | cons t ts ih =>
    have he : ev e (t::ts) = (t.2:R) * (t.1.map e).prod + ev e ts := by simp [ev]
    rw [mulTerms] at ih
    rw [he, mulTerms, List.flatMap_cons, ev_append, ev_attach e h₀, add_mul, ih]

private def expr (a b c : ℕ) : Terms :=
  let n := a+b+c+1
  let p := atPath (paths n)
  p n ++ ((List.range c).flatMap fun i => mulTerms (p (i+1)) (p (n-(i+1)))) ++
  shift 0 (-1) ((List.range c).flatMap fun i => mulTerms (p (b+i+1)) (p (n-(b+i+1))))

private theorem ev_expr {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → R)
    (a b c : ℕ) : chromatic x a b c = ev (elem x) (expr a b c) := by
  rw [chromatic_eq_spider, spider_expr, spiderExpr]
  simp only [expr, ev_append, ev_shift _ (elem_zero x), elem_zero, Int.cast_neg,
    Int.cast_one, mul_one, neg_one_mul, ← sub_eq_add_neg, ev_flat_range]
  rw [ev_path _ _ _ le_rfl]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [ev_mulTerms _ (elem_zero x), ev_path _ _ _ (by omega), ev_path _ _ _ (by omega)]
  · apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [ev_mulTerms _ (elem_zero x), ev_path _ _ _ (by omega), ev_path _ _ _ (by omega)]

/-- Both sign and weight checks inspect every generated key, including zeros. -/
def check (a b c : ℕ) : Bool :=
  let ts := expr a b c
  (ts.all fun t => decide (t.1.sum = a+b+c+1 ∧ 0 ∉ t.1)) &&
  ((ts.foldl accumulate ∅).toList.all fun t => decide (0 ≤ t.2))

theorem positive (a b c : ℕ) (h : check a b c = true) : EPositive a b c := by
  let ts := expr a b c
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hn : ∀ p, 0 ≤ coef ts p := by
    intro p
    let m := ts.foldl accumulate ∅
    have hh : m.getD p 0 = coef ts p := by
      simp [m, accumulated]
    rw [← hh, Std.HashMap.getD_eq_getD_getElem?]
    cases he : m[p]? with
    | none => exact le_refl _
    | some v =>
      have hm : (p,v) ∈ m.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr he
      exact h.2 (p,v) hm
  obtain ⟨ns,hw,he⟩ := positive_repr.{0} ts _ h.1 hn
  apply to_polynomial
  refine ⟨ns,hw,?_⟩
  intro ι _ _ R _ x
  exact (ev_expr x a b c).trans (he (elem x))

end Tiny

theorem pos853 : Spider.EPositive 8 5 3 := Tiny.positive 8 5 3 (by native_decide)

theorem pos1495 : Spider.EPositive 14 9 5 := Tiny.positive 14 9 5 (by native_decide)

end T1
