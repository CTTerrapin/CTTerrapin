import NewSpiderExec.Full
import ShortExec.Zero
import NewSpiderExec.Rows

namespace NewSpider.Scores

def bonus (L z r : Nat) : Nat :=
  if 3 ≤ L then scale * (14*L-23-4*z) * r / (6*L*(L-1)) else 0

def fullRow (p : Params) (qs : List Pick) (h : Nat) : DP.Row :=
  qs.foldl (push p h 1) (Array.replicate (p.E+1) 0)

def testZero (C : Comb) (par : Bool) (jump : Nat) (xs : Blocks) (d m cap : Nat) : Bool :=
  if par then
    let p := params C false xs d m jump
    Full.verify (fullRow p (picks C 593 xs)) (first p) m p.E
      (fun e t => cap + if d = 3 then bonus p.L (OneSearch.twos xs) (m-e-t) else 0)
  else test C false jump xs d m cap

end NewSpider.Scores
