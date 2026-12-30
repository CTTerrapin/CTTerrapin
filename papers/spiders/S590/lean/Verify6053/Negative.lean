import Std

/-!
# Strict exclusions above order 277

The literal CSV is the unmodified table from the computational proof package.
A row consists of the middle leg b, vertex count n, and three size/count pairs.
The coefficient calculation specializes Section 1 to partitions with no 1 or 2.
All arithmetic is exact. See Spider6053/Negatives.lean for the final theorems.
-/
namespace Spider6053.Negative

structure Witness where
  b : Nat
  n : Nat
  h : Nat
  x : Nat
  k : Nat
  y : Nat
  t : Nat
  z : Nat
  deriving Repr

def Witness.key (w : Witness) : Nat × Nat := (w.b, w.n)

def parseRow (s : String) : Option Witness := do
  match ← (s.trim.splitOn ",").mapM String.toNat? with
  | [b,n,h,x,k,y,t,z] => some ⟨b,n,h,x,k,y,t,z⟩
  | _ => none

def parseCSV (s : String) : Option (List Witness) := do
  let header :: lines := s.trim.splitOn "\n" | none
  guard (header.trim == "b,vertices,d1,m1,d2,m2,d3,m3")
  lines.mapM parseRow

def csv : String := include_str "exclusions.csv"

def rows : Option (List Witness) := parseCSV csv

/-- Pairs (middle leg, vertex count), in certificate order. -/
def keys : List (Nat × Nat) := (rows.getD []).map Witness.key

/-- The finite region is above 277 vertices, with 3 dividing b, 3 ≤ b < 210,
the long leg n-b-3 at least b, and below every applicable divisor cutoff. -/
def inDomain (b n : Nat) : Prop :=
  3 ≤ b ∧ b < 210 ∧ b % 3 = 0 ∧ 278 ≤ n ∧ 2*b+3 ≤ n ∧
  ∀ d ∈ [b+1,b+2], ∀ q ∈ List.range (d+1), 3 ≤ q → d % q = 0 → n < q*(d+1)

instance (b n : Nat) : Decidable (inDomain b n) := by
  unfold inDomain
  infer_instance

/-- There are at most three distinct part sizes. The first is used, and the
second size may be provided even if its count is zero. -/
def valid (w : Witness) : Prop :=
  3 ≤ w.h ∧ 0 < w.x ∧ w.h < w.k ∧
  (w.z = 0 ∨ w.k < w.t) ∧ w.h*w.x + w.k*w.y + w.t*w.z = w.n

instance (w : Witness) : Decidable (valid w) := by unfold valid; infer_instance

/-- Binomial coefficients outside the precomputed rectangle are still evaluated
exactly, so the cache bounds do not constrain the theorem. -/
def fallback : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => (n+1) * fallback n k / (k+1)

abbrev Table := Array (Array Nat)

def binom (table : Table) (n k : Nat) : Nat :=
  match table[n]? with
  | some r => match r[k]? with
    | some v => v
    | none => fallback n k
  | none => fallback n k

def nextRow (a : Table) (n width : Nat) : Array Nat :=
  Array.ofFn fun j : Fin (width+1) =>
    match j.val with
    | 0 => 1
    | k+1 => binom a n k + binom a n (k+1)

def pascal (width : Nat) : Nat → Table
  | 0 => #[Array.ofFn fun j : Fin (width+1) => if j.val = 0 then 1 else 0]
  | n+1 =>
    let a := pascal width n
    a.push (nextRow a n width)

/-- For given counts x, y, z of sizes h, k, t, the multinomial factor is
C(x+y+z,y) C(x+z,z). This function includes all factors (d-1)^m. -/
def H (C : Nat → Nat → Nat) (w : Witness) (x y z : Nat) : Nat :=
  C (x+y+z) y * C (x+z) z * (w.h-1)^x * (w.k-1)^y * (w.t-1)^z

/-- The four possibilities for the path numerator are the empty term or
one of the three part sizes. This form avoids dividing the mean in Section 1.
It also gives 1 for the empty path. -/
def pathCoeff (C : Nat → Nat → Nat) (w : Witness) (x y z : Nat) : Nat :=
  H C w x y z +
    (if x = 0 then 0 else H C w (x-1) y z) +
    (if y = 0 then 0 else H C w x (y-1) z) +
    (if z = 0 then 0 else H C w x y (z-1))

/-- Each submultiset of weight s contributes once. Given counts j and r
of the other two sizes, the first count i is unique because h is positive.
The equality test rejects overshoots and nonintegral solutions. -/
def productCoeff (C : Nat → Nat → Nat) (w : Witness) (s : Nat) : Nat :=
  ((List.range (w.z+1)).map fun r =>
    ((List.range (w.y+1)).map fun j =>
      let i := (s - w.k*j - w.t*r) / w.h
      if i ≤ w.x ∧ w.h*i + w.k*j + w.t*r = s then
        pathCoeff C w i j r * pathCoeff C w (w.x-i) (w.y-j) (w.z-r)
      else 0).sum).sum

/-- Section 1, shortest leg two. A witness has neither 1 nor 2 as a part,
so the two positive products involving P₁ or P₂ vanish. -/
def coefficient (C : Nat → Nat → Nat) (w : Witness) : Int :=
  (pathCoeff C w w.x w.y w.z : Int) -
    (productCoeff C w (w.b+1) : Int) - (productCoeff C w (w.b+2) : Int)

def before (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

instance (p q : Nat × Nat) : Decidable (before p q) := by unfold before; infer_instance

def sorted : List (Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | p :: q :: l => if before p q then sorted (q :: l) else false

def checkAll (C : Nat → Nat → Nat) (rs : List Witness) : Bool :=
  decide (rs.length = 84700) && sorted (rs.map Witness.key) &&
    rs.all (fun w => decide (valid w ∧ inDomain w.b w.n ∧ coefficient C w < 0))

/-- The dimensions affect only performance. -/
def auditRows (input : Option (List Witness)) (width height : Nat) : Bool :=
  match input with
  | none => false
  | some rs => checkAll (binom (pascal width height)) rs

end Spider6053.Negative
