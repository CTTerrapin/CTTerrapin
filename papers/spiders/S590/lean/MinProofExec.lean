import Census277.Defs

/-!
# A sieve shared across all triples of the same order

A line of hints proposes partitions h^x k^y for one vertex count n.
No input lists any excluded or surviving triples. The domain is generated
in Lean. Each proposal must have the right size and each removal requires
an exact strict inequality. Skipping a proposal can only weaken the sieve.

For one partition, tabulate the path product contributions by subweight,
then take cumulative sums. All leg pairs (b,c) use this same table.
-/
namespace MinProof
open Spider6053.Negative
open T1

abbrev Binom := Nat → Nat → Nat
abbrev Pair := Nat × Nat

structure Proposal where
  h : Nat
  k : Nat
  x : Nat
  y : Nat

def parseProposal (s : String) : Option Proposal := do
  let [h,k,x,y] ← (s.splitOn ",").mapM String.toNat? | none
  return ⟨h,k,x,y⟩

/-- Lines are indexed by n-10. Entries are space-separated h,k,x,y. -/
def parseHints (s : String) : Array (List Proposal) :=
  (s.trim.splitOn "\n").toArray.map fun line =>
    (line.splitOn " ").filterMap parseProposal

def hints : Array (List Proposal) := parseHints (include_str "MinProof/hints.txt")

def domain (n : Nat) : List Pair :=
  (List.range' 3 ((n-1)/3-2)).flatMap fun c =>
    (List.range' c ((n-1-c)/2+1-c)).map fun b => (b,c)

def allowed : List (Nat × Nat × Nat) :=
  [(8,5,3), (14,9,5), (590,576,3)]

def prod (C : Binom) (w : Proposal) (i j : Nat) : Nat :=
  path2 C w.h w.k i j * path2 C w.h w.k (w.x-i) (w.y-j)

def row (C : Binom) (w : Proposal) (a : Array Nat) (j : Nat) : Array Nat :=
  (List.range (w.x+1)).foldl (fun v i =>
    v.modify (w.h*i+w.k*j) (· + prod C w i j)) a

def weights (C : Binom) (n : Nat) (w : Proposal) : Array Nat :=
  (List.range (w.y+1)).foldl (row C w) (Array.replicate (n+1) 0)

@[inline] def value (a : Array Nat) (i : Nat) : Nat := a[i]?.getD 0

/-- Entry zero is zero, so the empty subpartition is never counted. -/
def cumulative (a : Array Nat) : Nat → Array Nat
  | 0 => #[0]
  | d+1 =>
    let r := cumulative a d
    r.push (value r d + value a (d+1))

def keep (p : Nat) (v : Array Nat) (bc : Pair) : Bool :=
  decide (value v (bc.1 + bc.2) ≤ p + value v bc.2 + value v bc.1)

def sift (C : Binom) (n : Nat) (v : List Pair) (w : Proposal) : List Pair :=
  if 2 ≤ w.h ∧ w.h < w.k ∧ w.h*w.x + w.k*w.y = n then
    let p := path2 C w.h w.k w.x w.y
    let r := cumulative (weights C n w) n
    v.filter (keep p r)
  else v

def orderCheck (C : Binom) (n : Nat) (ws : List Proposal) : Bool :=
  (ws.foldl (sift C n) (domain n)).all fun bc =>
    decide ((n-1-bc.1-bc.2, bc.1, bc.2) ∈ allowed)

def check (table : Array (List Proposal)) : Bool :=
  let C := binom (pascal 585 585)
  (List.range' 10 1161).all fun n => orderCheck C n (table[n-10]?.getD [])

end MinProof
