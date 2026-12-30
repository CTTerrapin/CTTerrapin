import Spider217.Statement
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Natural coefficients of the elementary symmetric polynomials

Use mathlib's partitions and integer polynomials. One function on partitions
works simultaneously for all finite alphabets. This is the stable formulation
of the identity, since every monomial uses only finitely many variables.
-/
namespace Spider
open MvPolynomial

/-- The same natural multiplicities for the elementary basis in every number of variables. -/
def EPositive (a b c : ℕ) : Prop :=
  ∃ A : Nat.Partition (a+b+c+1) → ℕ, ∀ m : ℕ,
    chromatic (X : Fin m → MvPolynomial (Fin m) ℤ) a b c =
      ∑ μ, A μ • esymmPart (Fin m) ℤ μ

/-- Convert the part lists to genuine unordered partitions and count repetitions. -/
private theorem collect_partitions (n : ℕ) (ns : List Part)
    (h : ∀ p ∈ ns, p.sum = n ∧ 0 ∉ p) :
    ∃ A : Nat.Partition n → ℕ, ∀ m : ℕ,
      (ns.map fun p => (p.map (esymm (Fin m) ℤ)).prod).sum =
        ∑ μ, A μ • esymmPart (Fin m) ℤ μ := by
  induction ns with
  | nil =>
    refine ⟨fun _ => 0, ?_⟩
    intro m
    simp
  | cons p ps ih =>
    obtain ⟨hp,hz⟩ := h p List.mem_cons_self
    obtain ⟨A,hA⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    let ν : Nat.Partition n :=
      ⟨p, fun {i} hi => Nat.pos_of_ne_zero (fun e => hz (e ▸ Multiset.mem_coe.mp hi)),
       (Multiset.sum_coe p).trans hp⟩
    refine ⟨fun μ => (if ν = μ then 1 else 0) + A μ, ?_⟩
    intro m
    rw [List.map_cons, List.sum_cons, hA]
    have hv : esymmPart (Fin m) ℤ ν = (p.map (esymm (Fin m) ℤ)).prod := by
      simp only [esymmPart, ν, Multiset.map_coe, Multiset.prod_coe]
    simp only [add_nsmul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
      Fintype.sum_ite_eq, hv]

theorem to_polynomial {a b c : ℕ} (h : UniformExpansion.{0,0} a b c) : EPositive a b c := by
  obtain ⟨ns,hw,he⟩ := h
  obtain ⟨A,hA⟩ := collect_partitions _ ns hw
  refine ⟨A, fun m => ?_⟩
  exact (he (X : Fin m → MvPolynomial (Fin m) ℤ)).trans (hA m)

/-- Leg lengths are in nonincreasing order and the shortest is at least two. -/
def TomConjecture : Prop :=
  ∀ a b c : ℕ, a ≥ b → b ≥ c → c ≥ 2 → (EPositive a b c ↔ (a,b,c) ∈ tomList)

theorem positive_of_check (cert : check217 = true) : EPositive 193 21 2 :=
  to_polynomial (uniform_of_check cert)

theorem refutation_of_check (cert : check217 = true) : ¬ TomConjecture := by
  intro h
  exact outsideList ((h 193 21 2 (by decide) (by decide) (by decide)).mp (positive_of_check cert))

end Spider
