import ShortExec

/-!
# Earlier stopping in short partitions

Fixing k copies while leaving the same lower bound d covers every
multiplicity at least k. This version attempts the bound for several
k even after the count of threes has been fixed.
-/
namespace NewSpider.ZeroSearch
open OneSearch

def scanFast (test : Test) (child : Blocks → Nat → Nat → Bool)
    (xs : Blocks) (d m : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, k =>
    let ys := insertBlock d k xs
    (k > 0 && (k ≤ 3 || k % (if d == 3 then 5 else 10) == 0) && check test false 1 ys d (m-k))
      || (((k == m && weight xs + d*k != 1170) || child ys (d+1) (m-k)) &&
         scanFast test child xs d m n (k+1))

def useParityFast (xs : Blocks) (d m : Nat) : Bool :=
  let z := twos xs
  let L := width xs + m
  (d == 3 && (100*z ≥ 28*L || (L ≥ 280 && z + 4*L ≥ 1172))) ||
  (d == 4 && count xs 3 == 0) ||
  (d == 5 && count xs 3 == 0 && (twos xs > 0 || 3 * count xs 4 ≥ width xs + m))

def visitFast (test : Test) : Nat → Blocks → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, xs, d, m =>
    check test false 1 xs d m || (useParityFast xs d m && check test true 1 xs d m) ||
      (m > 0 && d ≤ 593 &&
        (shortcuts test xs d m ||
        let lo := (d+1)*m - (1170-weight xs)
        scanFast test (visitFast test fuel) xs d m (m+1-lo) lo))

def byPairFast (test : Test) (L z : Nat) : Bool :=
  visitFast test 592 (insertBlock 2 z []) 3 (L-z)

end NewSpider.ZeroSearch

namespace NewSpider.Scores

/-- The thresholds only choose which proven upper bound to try. -/
def quickFast (C : Comb) (par : Bool) (jump : Nat) (xs : Blocks) (d m cap : Nat) : Bool :=
  if par && d == 3 && 100 * OneSearch.twos xs ≥ 37 * (width xs + m) then
    fastLong C par jump xs d m cap
  else quick C par jump xs d m cap

end NewSpider.Scores
