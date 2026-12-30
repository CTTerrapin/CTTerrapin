import Std

namespace NewSpider
abbrev Blocks := List (Nat × Nat)
def fixed (xs : Blocks) : List Nat :=
  xs.flatMap fun p => List.replicate p.2 p.1
def scale : Nat := 2^34

end NewSpider
