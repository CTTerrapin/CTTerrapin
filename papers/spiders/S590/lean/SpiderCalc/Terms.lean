import Std

namespace Spider
abbrev Part := List Nat
abbrev Terms := List (Part × Int)

def ins (d : Nat) : Part → Part
  | [] => [d]
  | a::as => if d ≤ a then d::a::as else a::ins d as

def addPart (d : Nat) (p : Part) : Part := if d = 0 then p else ins d p

def shift (d : Nat) (k : Int) (ts : Terms) : Terms :=
  ts.map (fun t => (addPart d t.1, k * t.2))

def coef (ts : Terms) (p : Part) : Int :=
  (ts.map (fun t => if t.1 = p then t.2 else 0)).sum

def prevPart (d : Nat) (p : Part) : Part := if d = 0 then p else p.erase d

def prevCoef (d : Nat) (p : Part) (f : Part → Int) : Int :=
  let q := prevPart d p
  if addPart d q = p then f q else 0

def unitPart (n : Nat) : Terms := [(addPart n [], 1)]

def expand (s : Nat → Terms) (n : Nat) : Terms := s n ++
  (List.range n).flatMap fun j =>
    if _ : j < n then
      if j = 0 then [] else shift (j+1) j (expand s (n-(j+1)))
    else []
termination_by n

def pathTerms := expand unitPart

def src (n : Nat) : Terms := unitPart n ++
  (if 1 ≤ n then shift (n-1) 1 [( [1], 1)] else []) ++
  (if 2 ≤ n then shift (n-2) 2 [([2], 1)] else []) ++
  (if 22 ≤ n then shift (n-22) (-1) (pathTerms 22) else []) ++
  (if 23 ≤ n then shift (n-23) (-1) (pathTerms 23) else [])

def formal := expand src

end Spider
