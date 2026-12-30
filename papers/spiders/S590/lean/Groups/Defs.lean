import Spider6053.Rounding
import Spider6053.Reduction
namespace G45

def cuts : List ℕ → List (List ℕ × List ℕ)
  | [] => [([],[])]
  | d::p => (cuts p).map (fun q => (d::q.1,q.2)) ++ (cuts p).map (fun q => (q.1,d::q.2))

def H (p : List ℕ) : ℚ :=
  (p.length.factorial : ℚ) * (p.map (fun (d : ℕ) => ((d : ℚ)-1))).prod

def recip (d : ℕ) : ℚ := 1 / ((d : ℚ)-1)
def A (p : List ℕ) : ℚ := 1 + (p.map recip).sum / p.length

def reward (r : ℕ) (M : List ℕ) : ℚ :=
  if r = 0 then Spider6053.R0 M.length (M.count 2) (A M)
  else Spider6053.R1 M.length (M.count 2) (A M)

def loss (b r : ℕ) (U V : List ℕ) : ℚ :=
  let w := U.sum
  let den := (U.length + V.length).choose U.length
  if r = 0 then
    if w = b+1 ∨ w = b+2 then A U * A V / den else 0
  else
    if w = b then A V / den
    else if w = b+1 then (A U + A V) / den
    else if w = b+2 then A U / den else 0

def totalLoss (b r : ℕ) (M : List ℕ) : ℚ :=
  ((cuts M).map fun q => loss b r q.1 q.2).sum

end G45
