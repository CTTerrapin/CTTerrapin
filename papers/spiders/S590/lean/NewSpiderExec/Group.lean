import NewSpiderExec.Basic
namespace NewSpider
namespace Scores

abbrev Comb := Nat → Nat → Nat
@[inline] def ceilDiv (a b : Nat) := (a+b-1)/b
def high (d : Nat) := ceilDiv scale (d-1)


structure Pick where
  i : Nat
  w : Nat
  u : Nat
  ways : Nat
deriving Repr

def Pick.add (C : Comb) (d t j : Nat) (g : Pick) : Pick :=
  ⟨j+g.i,j*d+g.w,j*high d+g.u,C t j*g.ways⟩

def more (C : Comb) (B d t : Nat) (g : Pick) : List Pick :=
  let top := if d = 0 then t else min t ((B-g.w)/d)
  (List.range (top+1)).map fun j => g.add C d t j

def picks (C : Comb) (B : Nat) : Blocks → List Pick
  | [] => [⟨0,0,0,1⟩]
  | (d,t)::xs => (picks C B xs).flatMap (more C B d t)

end Scores
end NewSpider
