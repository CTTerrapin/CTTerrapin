import Spider217.Coloring
import Spider217.Eval
import Spider217.Positive
import Spider217.Correct

/-!
# A finite-variable formulation of e-positivity

The same list of products works for every finite palette, every commutative
ring, and every assignment of color weights. Each occurrence has multiplicity
one. Repeated terms yield natural number coefficients. Choosing indeterminates
as weights gives the polynomial identity in each number of variables.
-/
namespace Spider
universe u v

/-- An elementary expansion with natural multiplicities, uniform in the alphabet. -/
def UniformExpansion (a b c : ℕ) : Prop :=
  ∃ ns : List Part, (∀ p ∈ ns, p.sum = a+b+c+1 ∧ 0 ∉ p) ∧
    ∀ {ι : Type v} [Fintype ι] [DecidableEq ι] {R : Type u} [CommRing R] (x : ι → R),
      chromatic x a b c = (ns.map fun p => (p.map (elem x)).prod).sum

/-- The complete list in Foster Tom, FPSAC 2025, Conjecture 2.16. -/
def tomList : List (ℕ × ℕ × ℕ) :=
  [(5,3,2), (6,4,2), (8,6,2), (9,7,2), (12,4,2), (8,5,3), (14,9,5)]

theorem outsideList : (193,21,2) ∉ tomList := by decide

theorem order217 : Fintype.card (Vertex 193 21 2) = 217 := vertex_count 193 21 2

/-- All reasoning, with the single Boolean evaluation separated out. -/
theorem uniform_of_check (cert : check217 = true) : UniformExpansion.{u,v} 193 21 2 := by
  obtain ⟨ns,hw,he⟩ := positive_repr.{u} (formal 217) 217 (wf_formal 217) (sufficient cert)
  refine ⟨ns,hw,?_⟩
  intro ι _ _ R _ x
  exact ((chromatic217 x).trans (ev_formal x).symm).trans (he (elem x))

end Spider
