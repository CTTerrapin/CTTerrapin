import NewSpiderExec.Full
import NewSpiderExec.Group

/-!
# A sparse certificate for the parity grid

Each cell (i,j) has a nonnegative integer reward at each level t.
Write it as a positive increment at t and a negative increment at t+1.
The level of a prefix is nondecreasing down the rows and across the
columns. Hence a negative increment can cancel earlier positive increments
of the same level, at the same column or to its left. Uncancelled positive
increments give a rigorous upper bound. No optimality claim is needed.

The table stores these residual increments, indexed by level and column.
Processing each cell in decreasing level order allows cancellation within
the same cell. The scan limit only affects the sharpness of the bound.
-/
namespace NewSpider.Grid
open DP Full
abbrev Table := Array Row
abbrev Sparse := Array (List (Nat × Nat))
abbrev Choose := Nat → Nat → Nat

def spend : Nat → Nat → Nat → Row → Row
  | 0, _, _, a => a
  | _+1, 0, _, a => a
  | j+1, rem+1, v, a =>
    if v = 0 then a else
    let x := get a j
    if x = 0 then spend j rem v a
    else spend j rem (v-x) (a.modify j (· - v))

@[inline] def update (a : Table) (j r t v : Nat) : Table :=
  (a.modify t (fun row => row.modify j (· + v))).modify (t+1) (spend (j+1) r v)

def sparse (a : Row) : List (Nat × Nat) :=
  (List.range a.size).foldl (fun xs k =>
    let v := get a k
    if v = 0 then xs else (k,v)::xs) []

def prepare (R : Reward) (m : Nat) : Sparse :=
  Array.ofFn fun h : Fin (m+1) => sparse (R h.val)

@[inline] def fetch (rs : Sparse) (h : Nat) := rs[h]?.getD []

structure Info where
  C : Choose
  rs : Sparse
  m : Nat
  E : Nat
  q : Nat
  e : Nat
  B : Nat
  reach : Nat

@[inline] def applyEntry (p : Info) (i j num den : Nat) (a : Table) (kv : Nat × Nat) : Table :=
  let k := kv.1
  let t := (k-i)/2
  if k < i || (k-i) % 2 != 0 || t > p.B ||
     (i+j == 0 && k != 0) || (i+j == p.m && k != p.E) then a else
    update a j p.reach t (Scores.ceilDiv (num*kv.2) den)

def cell (p : Info) (i j : Nat) (a : Table) : Table :=
  let num := p.C p.q i * p.C p.e j
  let den := p.C p.m (i+j)
  (fetch p.rs (i+j)).foldl (applyEntry p i j num den) a

def row (p : Info) (i : Nat) (a : Table) : Table :=
  (List.range (p.e+1)).foldl (fun b j => cell p i j b) a

def init (p : Info) : Table := Array.replicate (p.B+2) (Array.replicate (p.e+1) 0)

def table (p : Info) : Table :=
  (List.range (p.q+1)).foldl (fun a i => row p i a) (init p)

def total (a : Table) : Nat := (a.map (fun r => r.sum)).sum

def params (C : Choose) (rs : Sparse) (m E q : Nat) : Info :=
  ⟨C,rs,m,E,q,m-q,(E-q)/2,(1170-4*m-E+24)/4⟩

/-- Build the sparse rewards only if a fallback is requested. -/
@[noinline] def fallback (C : Choose) (R : Reward) (m E cap : Nat) : Nat → Bool :=
  let rs := Thunk.mk (fun _ => prepare R m)
  fun q => decide (total (table (params C rs.get m E q)) ≤ cap)

def verify (C : Choose) (R : Reward) (m E q cap : Nat) : Bool :=
  fallback C R m E cap q

end NewSpider.Grid
