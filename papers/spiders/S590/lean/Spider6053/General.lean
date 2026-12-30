import SpiderCalc.Terms

/-! The shortest-leg-two recurrence, with the middle leg as a parameter. -/
namespace Spider6053
open Spider

def source (b n : Nat) : Terms := unitPart n ++
  (if 1 ≤ n then shift (n-1) 1 [([1], 1)] else []) ++
  (if 2 ≤ n then shift (n-2) 2 [([2], 1)] else []) ++
  (if b+1 ≤ n then shift (n-(b+1)) (-1) (pathTerms (b+1)) else []) ++
  (if b+2 ≤ n then shift (n-(b+2)) (-1) (pathTerms (b+2)) else [])

def formal (b : Nat) := expand (source b)

theorem matches217 : formal 21 = Spider.formal := rfl

end Spider6053
