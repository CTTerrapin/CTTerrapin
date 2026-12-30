import MinProof.Graph
import MinProof.Checked

/-!
# The minimum order exclusion

The bound includes order 1170, giving uniqueness there as well as
excluding all smaller examples except the two familiar spiders.
-/
namespace MinProof

theorem exclusion {a b c : Nat} (hab : b ≤ a) (hbc : c ≤ b) (hc : 3 ≤ c)
    (hn : a+b+c+1 ≤ 1170) (he : Spider.EPositive a b c) :
    (a,b,c) ∈ [(8,5,3), (14,9,5), (590,576,3)] :=
  sound checked hab hbc hc hn (passes_of_epositive hc he)

theorem minimum {a b c : Nat} (hab : b ≤ a) (hbc : c ≤ b) (hc : 3 ≤ c)
    (he : Spider.EPositive a b c) (h₁ : (a,b,c) ≠ (8,5,3))
    (h₂ : (a,b,c) ≠ (14,9,5)) :
    1170 ≤ a+b+c+1 ∧ (a+b+c+1 = 1170 ↔ (a,b,c) = (590,576,3)) := by
  have only : a+b+c+1 ≤ 1170 → (a,b,c) = (590,576,3) := by
    intro hn
    simpa only [List.mem_cons, List.not_mem_nil, or_false, h₁, h₂, false_or]
      using exclusion hab hbc hc hn he
  have eq : (a,b,c) = (590,576,3) → a+b+c+1 = 1170 := by
    intro h
    simp only [Prod.mk.injEq] at h
    omega
  exact ⟨by by_contra h; have := eq (only (by omega)); omega,
    fun h => only h.le, eq⟩

end MinProof
