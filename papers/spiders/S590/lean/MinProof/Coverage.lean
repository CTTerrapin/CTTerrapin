import MinProof.Tables

/-!
# Coverage and soundness independent of the hint file

Every triple in the theorem's range is inspected. A triple satisfying all
the path inequalities remains after every proposed partition. Consequently
an accepted run forces membership in the three-element list.
-/
namespace MinProof
open Spider6053.Negative T1

theorem domain_iff {n b c : Nat} :
    (b,c) ∈ domain n ↔ 3 ≤ c ∧ c ≤ b ∧ 2*b+c < n := by
  simp only [domain, List.mem_flatMap, List.mem_map, List.mem_range', Nat.one_mul,
    Prod.mk.injEq]
  constructor
  · rintro ⟨t,⟨i,hi,ei⟩,s,⟨j,hj,ej⟩,hs,ht⟩
    omega
  · rintro ⟨hc,hb,hn⟩
    exact ⟨c,⟨c-3,by omega,by omega⟩, b,⟨b-c,by omega,by omega⟩,rfl,rfl⟩

def Passes (C : Binom) (n b c : Nat) : Prop :=
  ∀ h k x y, 2 ≤ h → h < k → h*x + k*y = n →
    cut C b c h k x y ≤ path2 C h k x y + cut C 0 c h k x y

private theorem stays {C : Binom} {n b c : Nat} (hn : b+c ≤ n)
    (hp : Passes C n b c) (ws : List Proposal) (v : List Pair)
    (hm : (b,c) ∈ v) : (b,c) ∈ ws.foldl (sift C n) v := by
  induction ws generalizing v with
  | nil => exact hm
  | cons w ws ih =>
    apply ih
    unfold sift
    split
    · rename_i ok
      exact List.mem_filter.mpr ⟨hm, keep_correct C w hn (hp _ _ _ _ ok.1 ok.2.1 ok.2.2)⟩
    · exact hm

/-- No assumption on the parser, generator or completeness of the hints. -/
theorem sound {table : Array (List Proposal)} (ht : check table = true)
    {a b c : Nat} (hab : b ≤ a) (hbc : c ≤ b) (hc : 3 ≤ c) (hn : a+b+c+1 ≤ 1170)
    (hp : Passes (binom (pascal 585 585)) (a+b+c+1) b c) :
    (a,b,c) ∈ allowed := by
  have ho : a+b+c+1 ∈ List.range' 10 1161 := by
    simp only [List.mem_range', Nat.one_mul]
    exact ⟨a+b+c+1-10, by omega, by omega⟩
  have hd : (b,c) ∈ domain (a+b+c+1) := domain_iff.mpr ⟨hc,hbc,by omega⟩
  have hs := List.all_eq_true.mp ht _ ho
  have hr := List.all_eq_true.mp hs _ (stays (by omega) hp _ _ hd)
  have he : a+b+c+1-1-b-c = a := by omega
  exact he ▸ (of_decide_eq_true hr : (a+b+c+1-1-b-c,b,c) ∈ allowed)

end MinProof
