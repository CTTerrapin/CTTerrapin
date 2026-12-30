import SpiderCalc.Source

/-!
# Sparse evaluation and sign propagation

No external candidate table is input. Cache entries are indexed by degree and
monomial separately. The extra recursion parameter bounds the recursion depth;
the proof in Correct.lean shows the initial bound is sufficient.
-/
namespace Spider
/-- Keep the last occurrence of each entry. -/
def distinctList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: xs => if a ∈ xs then distinctList xs else a :: distinctList xs

def deps (n : Nat) (p : Part) : List Nat :=
  (distinctList p).filter fun d =>
    decide (2 ≤ d) && decide (d ≤ n) && addPart d (prevPart d p) == p

abbrev Memo := Std.HashMap (Nat × Part) Int
abbrev History := List (List Part)

def readRow (h : History) (n : Nat) : List Part := h[n]?.getD []

def tests (h : History) (n : Nat) : List Part :=
  sourceTests n ++ (List.range (n-1)).flatMap fun i =>
    (readRow h i).map (addPart (n-i))

/-- Pass the two fields separately so the recursive call can reuse the
    table without preserving its previous version. -/
@[noinline] def accumulateCore (n : Nat) (p : Part)
    (run : Nat → Part → Memo → Int × Memo)
    (total : Int) (memo : Memo) (d : Nat) : Int × Memo :=
  let (v, c) := run (n-d) (prevPart d p) memo
  (total + (↑(d-1 : Nat) : Int) * v, c)

def accumulate (n : Nat) (p : Part)
    (run : Nat → Part → Memo → Int × Memo)
    (st : Int × Memo) (d : Nat) : Int × Memo :=
  accumulateCore n p run st.1 st.2 d

def lookup : Nat → Nat → Part → Memo → Int × Memo
  | 0, _, _, c => (0,c)
  | k+1, n, p, c =>
    match c[(n,p)]? with
    | some v => (v,c)
    | none =>
      let (v,c') := (deps n p).foldl (accumulate n p (lookup k)) (sourceVal n p, c)
      (v, c'.insert (n,p) v)

def keepNegative (n : Nat) (st : List Part × Memo) (p : Part) : List Part × Memo :=
  let (v,c) := lookup (n+1) n p st.2
  (if v < 0 then p :: st.1 else st.1, c)

def advance (n : Nat) (h : History) (c : Memo) : History × Memo :=
  let (ps,c') := (tests h n).foldl (keepNegative n) ([],c)
  (h ++ [distinctList ps], c')

def scan : Nat → History × Memo
  | 0 => ([], ∅)
  | n+1 =>
    let (h,c) := scan n
    advance n h c

end Spider
