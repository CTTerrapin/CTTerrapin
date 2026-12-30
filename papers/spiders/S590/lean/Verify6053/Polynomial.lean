import Std
/-!
Section 4.1. Direct formal polynomial multiplication. No interpolation, imported
coefficients, degree truncations or floating point arithmetic are used.
The third coordinate of an exponent triple is the exponent of z.
-/
namespace Spider6053.Poly
abbrev Exp := Nat × Nat × Nat
abbrev Terms := List (Exp × Int)
abbrev Table := Std.HashMap Exp Int

def plusE (a b : Exp) : Exp := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def addEntry (m : Table) (t : Exp × Int) : Table :=
  m.insert t.1 (m.getD t.1 0 + t.2)

def collect (p : Terms) : Table := p.foldl addEntry ∅

def reduce (p : Terms) : Terms :=
  let m := collect p
  (m.keys.map fun e => (e, m.getD e 0)).filter fun t => t.2 != 0

def times (p q : Terms) : Terms :=
  p.flatMap fun a => q.map fun b => (plusE a.1 b.1, a.2 * b.2)

inductive E where
  | term (e : Exp) (v : Int)
  | add (l r : E)
  | mul (l r : E)

def num (n : Nat) : E := .term (0,0,0) n
instance : Add E := ⟨E.add⟩
instance : Mul E := ⟨E.mul⟩
instance : Neg E := ⟨fun r => E.mul (.term (0,0,0) (-1)) r⟩
instance : Sub E := ⟨fun a b => a + -b⟩

def expand : E → Terms
  | .term e v => [(e,v)]
  | .add l r => reduce (expand l ++ expand r)
  | .mul l r => reduce (times (expand l) (expand r))

def prod (l : List E) : E := l.foldl (· * ·) (num 1)
def sum (l : List E) : E := l.foldl (· + ·) (num 0)
def fac (n : Nat) : Nat := (List.range n).foldl (fun x i => x*(i+1)) 1

/-- Exactly (-1)^(l-j) times choose(l,j) times 21! / l!. -/
def scalar (j l : Nat) : E :=
  let q := num (fac 21 / (fac j * fac (l-j)))
  if (l-j) % 2 = 0 then q else -q

def js := [1,2,4,5,7,8]

/-- The polynomial after clearing the positive denominators.
Here h = d*m, gap a = d*(m-k+a). For each j the factor t has been
cancelled against the first factor of the falling factorial (t)_l. -/
def cleared (k y d h : E) : E :=
  let gap := fun a => h - d*(k - num a)
  let tail := fun l => ((List.range (21-l)).map fun i => h - d*num (l+i))
  let base := prod ([num 6, num (fac 21), num 9*h - d*y] ++ tail 1 ++ [gap 0,gap 1,gap 2])
  let block := fun j =>
    let a := j / 3
    let t := k - num a
    let summand := fun s =>
      let l := j+s
      prod ([scalar j l] ++
        ((List.range (l-1)).map fun i => t - num (i+1)) ++
        ((List.range l).map fun i => d*(y - num i)) ++ tail l)
    prod ([sum ((List.range 14).map summand), num 9*t - num j,
        num 9*gap a - d*(y - num j)] ++
        (((List.range 3).filter (· != a)).map gap))
  sum (js.map block) - base

/-- Cases 2,3,4 stand for y fixed. Case 5 stands for y = 5 + v.
k = 70 + u, d = 60(1+z), h = 60L + 60Uz. -/
def cert (s : Nat) : E :=
  let k := num 70 + E.term (1,0,0) 1
  let y := if s = 5 then num 5 + E.term (0,1,0) 1 else num s
  let z := E.term (0,0,1) 1
  let lower := if s = 5 then (num 25*y + num 10)*k + num 8 else num 120*k
  let upper := (num 25*y + num 85)*k + num 68
  cleared k y (num 60 * (num 1 + z)) (lower + upper*z)

def atOrigin (e : Exp) : Bool := e == (0,0,0)

def passes (p : Terms) (s : Nat) : Bool :=
  p.length == (if s = 5 then 15625 else 625) &&
  p.all (fun t => decide (0 < t.2)) &&
  p.any (fun t => atOrigin t.1)

def check (s : Nat) : Bool := passes (expand (cert s)) s

end Spider6053.Poly
