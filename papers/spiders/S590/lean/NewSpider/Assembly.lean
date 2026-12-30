import NewSpider.LongSound
import NewSpider.SingleChecks
import NewSpider.OneUnit
import NewSpider.TwoUnits
import T1.Tiny
import MinProof

/-!
# The two statements and the finite obligations

All hypotheses below are proved by the separate verification modules.
The conclusion uses the same nonnegative integer multiplicities on
partitions for all finite palettes in the proper-colouring definition.
-/
namespace NewSpider
open G45 Scores

def completeRange (f : ℕ → Bool) (s n : ℕ) := (List.range' s n).all f

theorem glue {f : ℕ → Bool} {s m n : ℕ} (h : completeRange f s m = true)
    (k : completeRange f (s+m) n = true) : completeRange f s (m+n) = true := by
  unfold completeRange at *
  rw [← List.range'_append_1,List.all_append,h,k]
  rfl

theorem in_range {f : ℕ → Bool} {s m x : ℕ}
    (h : completeRange f s m = true) (hl : s ≤ x) (hu : x < s+m) : f x = true :=
  List.all_eq_true.mp h x (List.mem_range'_1.mpr ⟨hl,hu⟩)

theorem assemble {lo hi : ZeroSearch.Test}
    (hlo : ZeroSearch.Sound lo) (hhi : ZeroSearch.Sound hi)
    (h0 : completeRange (lengthCheck lo) 2 291 = true)
    (h1 : completeRange (lengthCheck hi) 293 293 = true)
    (hs : OneSearch.block 1 584 = true) :
    Spider.EPositive 590 576 3 := by
  apply from_cuts
  intro r M hM hw
  rcases r with _|(_|r)
  · rw [Nat.add_zero] at hw
    change 0 ≤ balance M
    by_cases h : 2 ≤ M.length
    · have ht := OneSearch.min_weight 2 M hM
      by_cases hl : M.length < 293
      · exact length_sound hlo M hM hw h (in_range h0 h hl)
      · exact length_sound hhi M hM hw h (in_range h1 (by omega) (by omega))
    · exact Zero.length_one M hw (by omega)
  · have hw' : M.sum = 1169 := by omega
    exact S590.One.nonneg M hM hw' (OneSearch.run_sound single_sound hs M hM hw')
  · let q := List.replicate (r+2) 1 ++ M
    have ht : cut 577 q + cut 578 q + cut 579 q ≤
        pathD q + cut 1 q + cut 2 q + cut 3 q := two_units _ (by omega) M hM 576
    change 0 ≤ balance q
    rw [balance]
    linarith only [ht]

theorem classification (he : Spider.EPositive 590 576 3) {a b c : ℕ}
    (hab : b ≤ a) (hbc : c ≤ b) (hc : 3 ≤ c) (hn : a+b+c+1 ≤ 1170) :
    Spider.EPositive a b c ↔ (a,b,c) ∈ [(8,5,3), (14,9,5), (590,576,3)] := by
  refine ⟨MinProof.exclusion hab hbc hc hn, ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
  · exact T1.pos853
  · exact T1.pos1495
  · exact he

def WangWang : Prop :=
  ∀ a b c : ℕ, b ≤ a → c ≤ b → 3 ≤ c →
    (Spider.EPositive a b c ↔ (a,b,c) ∈ [(8,5,3), (14,9,5)])

theorem refutation (he : Spider.EPositive 590 576 3) : ¬ WangWang := by
  intro h
  exact (by decide : (590,576,3) ∉ [(8,5,3), (14,9,5)]) <|
    (h 590 576 3 (by decide) (by decide) (by decide)).mp he

end NewSpider
