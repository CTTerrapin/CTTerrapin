import NewSpider.Margins
import MinProof.Scope
import NewSpider.Reduction
import NewSpider.AllSingleton
import NewSpider.AllLongs
import NewSpider.AllShorts

/-!
# A Lean 4 Formalization of the Smallest Counterexample to Wang and Wang’s e-Positivity Conjecture

C. T. Terrapin

This file formalizes the classification and unique minimum established by
D. G. L. Wang, W. Z. Y. Wang and K. Zhang in Theorem 1.2 and Corollary 1.3
of [Elementary positivity of three-legged spiders and the conjectures of Tom and Wang–Wang](https://github.com/watsonzywang7/three-legged-spiders/blob/435c5d44750097a8cac2bebb8726e315a4df488b/spiders.pdf).

The main statements use proper colourings of the actual
spider graph and natural coefficients on partitions. The same expansion
works over every finite alphabet. No C++ calculation is an input.
-/
namespace Spider1170
open NewSpider

/-- Theorem 1. -/
theorem positive : Spider.EPositive 590 576 3 :=
  reduction OneSearch.allSingleton Scores.allShorts Scores.allLongs

/-- Theorem 2. The complete list up to and including order 1,170. -/
theorem classification {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b) (hc : 3 ≤ c)
    (hn : a+b+c+1 ≤ 1170) :
    Spider.EPositive a b c ↔ (a,b,c) ∈ [(8,5,3), (14,9,5), (590,576,3)] :=
  NewSpider.classification positive hab hbc hc hn

/-- The order counts the central vertex exactly once. -/
theorem order : Fintype.card (Spider.Vertex 590 576 3) = 1170 :=
  Spider.vertex_count 590 576 3

/-- The same spider also lies outside the longer list in Tom's conjecture. -/
theorem outsideTom : Spider.EPositive 590 576 3 ∧ (590,576,3) ∉ Spider.tomList :=
  ⟨positive, by decide⟩

theorem counterexample : ¬ WangWang := refutation positive

/-- Existence, minimality, and uniqueness of the minimizer. -/
theorem unique_minimum :
    Spider.EPositive 590 576 3 ∧
    ∀ a b c : ℕ, b ≤ a → c ≤ b → 3 ≤ c → Spider.EPositive a b c →
      (a,b,c) ≠ (8,5,3) → (a,b,c) ≠ (14,9,5) →
      1170 ≤ a+b+c+1 ∧ (a+b+c+1 = 1170 ↔ (a,b,c) = (590,576,3)) :=
  ⟨positive, fun _ _ _ hab hbc hc he h₁ h₂ => MinProof.minimum hab hbc hc he h₁ h₂⟩

end Spider1170

#print axioms Spider1170.positive
#print axioms Spider1170.classification
#print axioms Spider1170.counterexample
#print axioms Spider1170.unique_minimum

/-- Reject any dependency outside the three standard logical axioms
and the native Boolean evaluation used in the finite certificates. -/
private def checkDependencies (decl : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  for ax in ← Lean.collectAxioms decl do
    unless [``propext, ``Classical.choice, ``Quot.sound, ``Lean.ofReduceBool].contains ax do
      throwError "Unexpected axiom {ax} in {decl}"

run_cmd checkDependencies ``Spider1170.positive
run_cmd checkDependencies ``Spider1170.classification
run_cmd checkDependencies ``Spider1170.counterexample
run_cmd checkDependencies ``Spider1170.unique_minimum
