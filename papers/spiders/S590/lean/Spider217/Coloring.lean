import Spider217.Graph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Explicit vertex-coloring semantics

The spider has one central vertex and three disjoint chains of new vertices.
Each assignment is a function from this vertex type to an arbitrary finite
palette. Its weight is zero unless the endpoints of every edge differ.
-/

namespace Spider

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- First the center, then the three legs in order, omitting the center. -/
abbrev Vertex (a b c : ℕ) := Unit ⊕ Fin a ⊕ Fin b ⊕ Fin c

theorem vertex_count (a b c : ℕ) : Fintype.card (Vertex a b c) = a+b+c+1 := by
  simp only [Vertex, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Vertex i on this chain must differ in color from its predecessor.
Prepending the center color t makes that predecessor the center for i = 0. -/
def properLeg {n : ℕ} (t : ι) (f : Fin n → ι) : Prop :=
  ∀ i : Fin n, f i ≠ Fin.cons (α := fun _ => ι) t f i.castSucc

instance {n : ℕ} (t : ι) (f : Fin n → ι) : Decidable (properLeg t f) := by
  unfold properLeg
  infer_instance

/-- The three edge families of the spider. -/
def proper {a b c : ℕ} (w : Vertex a b c → ι) : Prop :=
  properLeg (w (.inl ())) (fun i : Fin a => w (.inr (.inl i))) ∧
  properLeg (w (.inl ())) (fun i : Fin b => w (.inr (.inr (.inl i)))) ∧
  properLeg (w (.inl ())) (fun i : Fin c => w (.inr (.inr (.inr i))))

instance {a b c : ℕ} (w : Vertex a b c → ι) : Decidable (proper w) := by
  unfold proper
  infer_instance

/-- Direct definition, summing vertex products over all proper assignments. -/
def chromatic (x : ι → R) (a b c : ℕ) : R :=
  ∑ w : Vertex a b c → ι, if proper w then ∏ v, x (w v) else 0

omit [Fintype ι] [DecidableEq ι] in
private theorem properLeg_cons {n : ℕ} (t s : ι) (f : Fin n → ι) :
    properLeg t (Fin.cons (α := fun _ => ι) s f) ↔ s ≠ t ∧ properLeg s f := by
  unfold properLeg
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc, Fin.cons_succ]

private def legWeight (x : ι → R) {n : ℕ} (t : ι) (f : Fin n → ι) : R :=
  if properLeg t f then ∏ i, x (f i) else 0

omit [Fintype ι] in
private theorem legWeight_cons (x : ι → R) {n : ℕ} (t s : ι) (f : Fin n → ι) :
    legWeight x t (Fin.cons (α := fun _ => ι) s f) =
      if s = t then 0 else x s * legWeight x s f := by
  unfold legWeight
  rw [Fin.prod_univ_succ]
  by_cases h : s = t <;> by_cases k : properLeg s f <;>
    simp only [properLeg_cons, Fin.cons_zero, Fin.cons_succ, h, k, ite_true, ite_false,
      not_true_eq_false, ne_eq, not_false_eq_true, true_and, false_and, mul_zero]

private theorem ray_sum (x : ι → R) (n : ℕ) (t : ι) :
    ray x n t = ∑ f : Fin n → ι, legWeight x t f := by
  induction n generalizing t with
  | zero =>
    rw [ray_zero, Fintype.sum_unique]
    simp [legWeight, properLeg]
  | succ n ih =>
    rw [ray, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ι)),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    change (if s = t then 0 else x s * ray x n s) =
      ∑ f : Fin n → ι, legWeight x t (Fin.cons (α := fun _ => ι) s f)
    rw [ih, Finset.mul_sum]
    by_cases h : s = t <;> simp only [legWeight_cons, h, ite_true, ite_false,
      Finset.sum_const_zero]

private def splitAssignment (a b c : ℕ) (ι : Type*) :
    (Vertex a b c → ι) ≃ ι × (Fin a → ι) × (Fin b → ι) × (Fin c → ι) :=
  (Equiv.sumArrowEquivProdArrow Unit _ ι).trans <|
    Equiv.prodCongr (Equiv.funUnique Unit ι) <|
      (Equiv.sumArrowEquivProdArrow (Fin a) _ ι).trans <|
        Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow (Fin b) (Fin c) ι)

/-- The recursive ray construction agrees with the sum over all vertex maps. -/
theorem chromatic_eq_spider (x : ι → R) (a b c : ℕ) :
    chromatic x a b c = spider x a b c := by
  unfold chromatic
  let wgt := fun p : ι × (Fin a → ι) × (Fin b → ι) × (Fin c → ι) =>
    x p.1 * legWeight x p.1 p.2.1 * legWeight x p.1 p.2.2.1 * legWeight x p.1 p.2.2.2
  trans ∑ p, wgt p
  · apply Fintype.sum_equiv (splitAssignment a b c ι)
    intro w
    let t := w (.inl ())
    let f := fun i : Fin a => w (.inr (.inl i))
    let g := fun i : Fin b => w (.inr (.inr (.inl i)))
    let h := fun i : Fin c => w (.inr (.inr (.inr i)))
    simp only [Vertex, Fintype.prod_sum_type, Fintype.prod_unique]
    change (if properLeg t f ∧ properLeg t g ∧ properLeg t h then
        x t * ((∏ i, x (f i)) * ((∏ i, x (g i)) * ∏ i, x (h i))) else 0) =
      x t * legWeight x t f * legWeight x t g * legWeight x t h
    by_cases hf : properLeg t f <;> by_cases hg : properLeg t g <;>
      by_cases hh : properLeg t h <;> simp [legWeight, hf, hg, hh, mul_assoc]
  · simp only [wgt, Fintype.sum_prod_type, spider, ray_sum, ← Finset.mul_sum,
      ← Finset.sum_mul]

/-- The order-217 decomposition starting with the sum over vertex maps. -/
theorem chromatic217 (x : ι → R) :
    chromatic x 193 21 2 = path x 217 + path x 1 * path x 216 +
      path x 2 * path x 215 - path x 22 * path x 195 - path x 23 * path x 194 := by
  rw [chromatic_eq_spider, spider217]

end Spider
