import NewSpiderExec.Single

/-! # Multiplicity traversal for partitions without ones

Each call tests an entire family of completions. An early exit while
processing threes retains the old minimum three, and therefore covers
the remaining multiplicities. Modular shortcuts first test the
all-multiples case, then distinguish one nonmultiple. In the recursive
variant only the largest remaining nonmultiple is fixed at each step.
-/
namespace NewSpider.ZeroSearch
open OneSearch

abbrev Test := Bool → Nat → Blocks → Nat → Nat → Nat → Bool

def count (xs : Blocks) (d : Nat) : Nat := (xs.map fun p => if p.1 = d then p.2 else 0).sum

def cap (xs : Blocks) (m : Nat) : Nat :=
  let L := width xs + m
  let T := L*scale + lower xs + m*m*scale/(1170-weight xs-m)
  2*scale + 4*twos xs*scale*(T-2*scale)/((L-1)*T) +
    3*count xs 3*scale*(2*T-3*scale)/(2*(L-1)*T)

def check (test : Test) (par : Bool) (jump : Nat) (xs : Blocks) (d m : Nat) : Bool :=
  let T := 1170 - weight xs
  (m == 0 && T != 0) || T < d*m || (T-d*m) % jump != 0 ||
    test par jump xs d m (cap xs m)

/-- All unknowns are multiples of p. Round the current lower bound upward. -/
def multiples (test : Test) (xs : Blocks) (d m p : Nat) : Bool :=
  check test false p xs (((d+p-1)/p)*p) m

def candidates (xs : Blocks) (d m p : Nat) : List Nat :=
  (List.range' d ((1170 - weight xs - (m-1)*d + 1) - d)).filter (fun x => x % p != 0)

def skip (test : Test) (xs : Blocks) (d m p : Nat) : Bool :=
  m ≥ 2 && multiples test xs d m p &&
  (candidates xs d m p).all (fun x => check test false 1 ((x,1)::xs) d (m-1))

def exceptions (test : Test) (p : Nat) : Nat → Blocks → Nat → List Nat → Bool
  | 0, _, _, _ => false
  | dep+1, xs, m, cs =>
    let d := 2*p
    multiples test xs d m p &&
      let bad := cs.filter fun x =>
        x ≤ 1170 - weight xs - (m-1)*d && (m != 1 || weight xs + x == 1170)
        && !check test false 1 ((x,1)::xs) d (m-1)
      bad.all fun x =>
        exceptions test p dep ((x,1)::xs) (m-1) (bad.filter (fun a => a ≤ x))

def shortcuts (test : Test) (xs : Blocks) (d m : Nat) : Bool :=
  let L := width xs + m
  let p := d/2
  ((d == 10 || d == 14) && twos xs == 0 && count xs 3 == 0 &&
    L ≥ 133 && L ≤ 228 && count xs p * 2 > L &&
    exceptions test p 8 xs m (candidates xs d m p)) ||
  (d ≥ 8 && d ≤ 23 && (1170 - weight xs) % 7 != 0 &&
    count xs 7 * 2 > L && xs.all (fun q => q.1 ≥ 7) && skip test xs d m 7) ||
  (d ≥ 6 && d ≤ 11 && count xs 5 * 2 > L &&
    xs.all (fun q => q.1 % 5 == 0) && skip test xs d m 5) ||
  (d ≥ 5 && d % 2 == 1 && count xs 4 * 3 ≥ L &&
    xs.all (fun q => q.1 % 2 == 0) && skip test xs d m 2)

def scan (test : Test) (child : Blocks → Nat → Nat → Bool)
    (xs : Blocks) (d m : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, k =>
    let ys := insertBlock d k xs
    (d == 3 && k > 0 && (k ≤ 3 || k % 5 == 0) && check test false 1 ys d (m-k))
      || (((k == m && weight xs + d*k != 1170) || child ys (d+1) (m-k)) &&
         scan test child xs d m n (k+1))

def useParity (xs : Blocks) (d m : Nat) : Bool :=
  (d == 3 && width xs + m ≥ 293) ||
  (d == 4 && count xs 3 == 0) ||
  (d == 5 && count xs 3 == 0 && twos xs > 0)

def visit (test : Test) : Nat → Blocks → Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel+1, xs, d, m =>
    check test false 1 xs d m || (useParity xs d m && check test true 1 xs d m) ||
      (m > 0 && d ≤ 593 &&
        (shortcuts test xs d m ||
        let lo := (d+1)*m - (1170-weight xs)
        scan test (visit test fuel) xs d m (m+1-lo) lo))

def byPair (test : Test) (L z : Nat) : Bool :=
  visit test 592 (insertBlock 2 z []) 3 (L-z)

end NewSpider.ZeroSearch
