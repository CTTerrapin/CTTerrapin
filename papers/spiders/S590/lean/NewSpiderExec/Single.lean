import NewSpiderExec.Basic

/-! # Executable multiplicity search for a single singleton

The search is parameterized by a Boolean certificate checker. No result is
inferred from a failed test or the fuel limit. All arithmetic on lower and
upper costs is rounded in the direction that decreases the allowed cost.
-/
namespace NewSpider.OneSearch

abbrev Test := Blocks → Nat → Nat → Nat → Bool

def width (xs : Blocks) : Nat := (xs.map Prod.snd).sum
def weight (xs : Blocks) : Nat := (xs.map fun p => p.2 * p.1).sum
def twos (xs : Blocks) : Nat := (xs.map fun p => if p.1 = 2 then p.2 else 0).sum

def up (a b : Nat) : Nat := (a + b - 1) / b

def upper (xs : Blocks) : Nat :=
  (xs.map fun p => if 4 ≤ p.1 then p.2 * up scale (p.1 - 1) else 0).sum

def lower (xs : Blocks) : Nat :=
  (xs.map fun p => p.2 * (scale / (p.1 - 1))).sum

def cap (xs : Blocks) (d m : Nat) : Nat :=
  let L := width xs + m
  let U := upper xs + m * up scale (max 3 (d - 1))
  let V := lower xs + (m * m * scale) / (1169 - weight xs - m)
  2 * (scale + twos xs * (V - scale) / ((L - 1) * L) - up U L)

def insertBlock (d n : Nat) (xs : Blocks) : Blocks :=
  if n = 0 then xs else (d,n)::xs

/-- If the known weight is a multiple of five, some remaining part is not.
One test per possible value of that part can close a difficult node. -/
def distinguish (test : Test) (xs : Blocks) (d m c : Nat) : Bool :=
  d == 10 && width xs > 100 && weight xs % 5 == 0 && m > 0 &&
    (List.range' d ((1169 - weight xs - (m-1)*d + 1) - d)).all fun x =>
      x % 5 == 0 || (m == 1 && weight xs + x != 1169) ||
        test ((x,1)::xs) d (m-1) c

def visit (test : Test) : Nat → Blocks → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, xs, d, m =>
    let c := cap xs d m
    c ≥ 2 * scale || test xs d m c || distinguish test xs d m c ||
      (m > 0 && d ≤ 592 &&
        let lo := (d+1)*m - (1169 - weight xs)
        (List.range' lo (m+1-lo)).all fun k =>
          (k == m && weight xs + d*k != 1169) ||
            visit test fuel (insertBlock d k xs) (d+1) (m-k))

def byLength (test : Test) (L : Nat) : Bool :=
  visit test 592 [] 2 L

def run (test : Test) : Bool :=
  (List.range' 1 584).all (byLength test)

end NewSpider.OneSearch
