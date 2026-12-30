import NewSpiderExec.Group
import NewSpiderExec.DP
import Verify6053.Negative

namespace NewSpider.Scores
open DP

structure Params where
  C : Comb
  single : Bool
  L : Nat
  m : Nat
  d : Nat
  step : Nat
  E : Nat
  known : Nat
  upper : Nat

def targets (single : Bool) : List Nat :=
  if single then [577,578,591,592] else [577,578,579,591,592,593]

def width (xs : Blocks) := (xs.map Prod.snd).sum
def weight (xs : Blocks) := (xs.map fun p => p.2*p.1).sum
def upper (xs : Blocks) := (xs.map fun p => p.2*high p.1).sum

def params (C : Comb) (single : Bool) (xs : Blocks) (d m step : Nat) : Params :=
  let E := ((if single then 1169 else 1170) - weight xs - d*m) / step
  ⟨C, single, width xs+m, m, d, step, E, weight xs, upper xs⟩

def first (p : Params) : Nat :=
  ceilDiv (577 - p.known - p.step*p.E) p.d

/-- Returns twice the scaled contribution, or the single contribution
on the central row. The rounding division is performed once. -/
def amount (p : Params) (h mult : Nat) (q : Pick) : Nat :=
  let j := q.i + h
  let k := p.L-j
  let a := q.ways * p.C p.m h * mult
  let b := p.C p.L j
  if p.single then ceilDiv (a*scale) b else
    let r := high (max 4 p.d)
    let u := q.u + h*r
    let v := (p.upper - q.u) + (p.m-h)*r
    ceilDiv (a*(j*scale+u)*(k*scale+v)*p.L) (b*j*k*(p.L*scale+u+v))

@[inline] def deposit (base step x : Nat) (a : Row) (w : Nat) : Row :=
  if base ≤ w && (w-base)%step == 0 then a.modify ((w-base)/step) (·+x) else a

@[inline] def push (p : Params) (h mult : Nat) (a : Row) (q : Pick) : Row :=
  let s := q.w + h*p.d
  if s > 593 || s + p.step*p.E < 577 then a else
    (targets p.single).foldl (deposit s p.step (amount p h mult q)) a

def addRow (p : Params) (qs : List Pick) (h : Nat) (a : Row) : Row :=
  if 2*h > p.m then a else
    qs.foldl (push p h (if 2*h = p.m then 1 else 2)) a

def test (C : Comb) (single : Bool) (step : Nat) (xs : Blocks) (d m cap : Nat) : Bool :=
  let p := params C single xs d m step
  verify project (addRow p (picks C 593 xs)) (first p) m p.E (2*cap)

open Spider6053.Negative in
def choose : Comb := binom (pascal 585 585)

end NewSpider.Scores
