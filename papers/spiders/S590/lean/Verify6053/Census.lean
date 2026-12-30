import Verify6053.Negative

/-! Exhaustive accounting for the CSV and the eight output files. -/
namespace Spider6053.Census
open Negative

abbrev Key := Nat × Nat
def parseKey (s : String) : Option Key := do
  let [a,b,c,n] ← (s.trim.splitOn ",").mapM String.toNat? | none
  guard (decide (2 ≤ b ∧ b ≤ a ∧ c = 2 ∧ n = a+b+3))
  return (b,n)

def parseList (s : String) : Option (List Key) := do
  let hdr :: rest := s.trim.splitOn "\n" | none
  guard (hdr.trim == "a,b,c,vertices")
  rest.mapM parseKey

def table := parseList (include_str "Spider_Classification.csv")
def listed := table.getD []
def readOrders (b : Nat) (s : String) : List Key :=
  (((s.trim.splitOn "\n").mapM fun (x : String) => x.trim.toNat?).getD []).map (b,·)

def small : List Key := [(3,11),(4,13),(4,19),(6,17),(7,19)]
def earlier : List Key := small ++ [(21,217),(36,271),(36,274),(36,277)]

def outputs : List Key :=
  readOrders 21 (include_str "orders_21.txt") ++
  readOrders 36 (include_str "orders_36.txt") ++
  readOrders 45 (include_str "orders_45.txt") ++
  readOrders 57 (include_str "orders_57.txt") ++
  readOrders 60 (include_str "orders_60.txt") ++
  readOrders 72 (include_str "orders_72.txt") ++
  readOrders 81 (include_str "orders_81.txt") ++
  readOrders 105 (include_str "orders_105.txt")

def limits (b : Nat) : List Nat :=
  [b+1,b+2].flatMap fun d =>
    (((List.range (d+1)).filter fun h => decide (3 ≤ h ∧ d % h = 0))).map (· * (d+1))

def bound (fallback : Nat) : List Nat → Nat
  | [] => fallback
  | d :: ds => min d (bound fallback ds)

def stop (b : Nat) := bound ((b+1)*(b+2)) (limits b)
def row (b : Nat) : List Key :=
  let lo := max 278 (2*b+3)
  (List.range' lo (stop b - lo)).map (b,·)
def domain : List Key :=
  ((List.range 210).filter (fun b => decide (3 ≤ b ∧ b % 3 = 0))).flatMap row

abbrev Index := Std.HashMap Key Unit
def addKey (m : Index) (k : Key) := m.insert k ()
def keep (dom neg : List Key) :=
  let ix := neg.foldl addKey ∅
  dom.filter fun key => !(ix.contains key)

def late (l : List Key) := l.filter fun k => decide (277 < k.2)
def early (l : List Key) := l.filter fun k => decide (k.2 ≤ 277)

def audit (t : Option (List Key)) (out dom neg : List Key) : Bool :=
  match t with
  | none => false
  | some l =>
    sorted l && l.length == 6053 && l == small ++ out &&
    out.length == 6048 && early l == earlier && (late l).length == 6044 &&
    dom.length == 90744 && late l == keep dom neg
end Spider6053.Census
