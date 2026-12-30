import Std

/-!
# Integer upper concave envelope for one-colour deletion

Points have abscissae 0,1,… and ordinates in a row of natural numbers.
The stack is a list of indices, rightmost first. Every new point is pushed
once. Popped points are discarded permanently. All tests are exact integer
comparisons and interpolation rounds upward only once.
-/
namespace NewSpider
namespace Hull

@[inline] def ordinate (p : Array Nat) (t : Nat) : Nat :=
  p[t]?.getD 0

/-- Keep the middle point just when it is strictly above the chord. -/
@[inline] def corner (p : Array Nat) (x y z : Nat) : Bool :=
  decide (ordinate p x * (z-y) + ordinate p z * (y-x) < ordinate p y * (z-x))

def insert (p : Array Nat) (z : Nat) : List Nat → List Nat
  | y :: x :: xs =>
    if corner p x y z then z :: y :: x :: xs else insert p z (x :: xs)
  | xs => z :: xs

@[inline] def interpolate (p : Array Nat) (h w x y : Nat) : Nat :=
  let d := (y-x)*h
  (ordinate p x * (y*h-w) + ordinate p y * (w-x*h) + d - 1) / d

/-- The target abscissa is w/h. The search stops at a bracketing edge. -/
def query (p : Array Nat) (h w : Nat) : List Nat → Nat
  | y :: x :: xs =>
    if x*h ≤ w then interpolate p h w x y else query p h w (x :: xs)
  | _ => ordinate p 0

def loop (p : Array Nat) (h : Nat) : Nat → List Nat → Array Nat → Array Nat
  | 0, _, out => out
  | n+1, xs, out =>
    let z := out.size
    let ys := insert p z xs
    let v := query p h ((h-1)*z) ys
    loop p h n ys (out.push v)

end Hull

/-- One complete row of deletion bounds. The first row (h=1) always
projects onto the leftmost input point. -/
def project (h : Nat) (prev : Array Nat) : Array Nat :=
  if h ≤ 1 then Array.replicate prev.size (Hull.ordinate prev 0)
  else Hull.loop prev h prev.size [] (Array.mkEmpty prev.size)

end NewSpider
