import NewSpider.Mark
import NewSpider.ZeroBase

/-! # Exact rational scores and their rounded integer upper bounds -/
namespace NewSpider.Scores
open G45

def order (s : Bool) : ℕ := if s then 1169 else 1170

def fee (s : Bool) (d : ℕ) (I J U V : List ℕ) : ℚ :=
  if I.sum + U.sum ∈ targets s then
    if s then 1 else Zero.F (I.length+U.length) (J.length+V.length)
      (mark d I U) (mark d J V)
  else 0

theorem fee_zero (d : ℕ) : fee false d = Zero.charge (mark d) := by
  funext I J U V
  have ht : I.sum+U.sum ∈ targets false ↔ Zero.target (I.sum+U.sum) := by
    simp [targets, Zero.target]; omega
  simp [fee,ht,Zero.charge]

theorem fee_perm (s : Bool) (d : ℕ) (U V : List ℕ) {I J I' J' : List ℕ}
    (hi : I.Perm I') (hj : J.Perm J') : fee s d I J U V = fee s d I' J' U V := by
  simp only [fee, mark, hi.length_eq, hj.length_eq, hi.sum_eq,
    (hi.map high).sum_eq, (hj.map high).sum_eq]

theorem fee_rev {s : Bool} (d : ℕ) (I J U V : List ℕ)
    (hw : I.sum + J.sum + (U.sum + V.sum) = order s) :
    fee s d I J U V = fee s d J I V U := by
  have ht : I.sum + U.sum ∈ targets s ↔ J.sum + V.sum ∈ targets s := by
    cases s <;> simp [targets,order] at * <;> omega
  simp only [fee,ht]
  rw [show Zero.F (I.length+U.length) (J.length+V.length) (mark d I U) (mark d J V) =
    Zero.F (J.length+V.length) (I.length+U.length) (mark d J V) (mark d I U) by
      rw [Zero.F,Zero.F,add_comm ((I.length+U.length:ℕ):ℚ),mul_comm (mark d I U),
          add_comm (_ * mark d I U)]]

private theorem cost_bound (j k u v a b : ℕ) (hj : 0 < j) (hk : 0 < k) (hb : 0 < b) :
    (a:ℚ) / b * scale * Zero.F j k (((j*scale+u:ℕ):ℚ)/((j*scale:ℕ):ℚ))
      (((k*scale+v:ℕ):ℚ)/((k*scale:ℕ):ℚ)) ≤
    (ceilDiv (a*(j*scale+u)*(k*scale+v)*(j+k)) (b*j*k*((j+k)*scale+u+v)) : ℚ) := by
  have hs := scale_pos
  refine le_trans (le_of_eq ?_) (ceil_correct _ _ (by positivity))
  rw [Zero.F]
  push_cast
  have hh : ((j:ℚ)+k)*scale + u + v ≠ 0 := by positivity
  have h1 : (j:ℚ)*((j*scale+u)/(j*scale)) = (j*scale+u)/(scale:ℚ) := by
    field_simp; ring
  have h2 : (k:ℚ)*((k*scale+v)/(k*scale)) = (k*scale+v)/(scale:ℚ) := by
    field_simp; ring
  rw [h1,h2,← add_div,show (j:ℚ)*scale+u+(k*scale+v)=((j:ℚ)+k)*scale+u+v by ring]
  field_simp
  ring

theorem amount_bound (p : Params) (h m : ℕ) (q : Pick) (j k u v : ℕ)
    (hj : j = q.i+h) (hl : p.L = j+k) (hj' : 0 < j) (hk : 0 < k)
    (hu : u = q.u + h*high (max 4 p.d))
    (hv : v = (p.upper-q.u)+(p.m-h)*high (max 4 p.d)) (hC : p.C = Nat.choose) :
    ((q.ways * p.C p.m h * m:ℕ):ℚ) / p.C p.L j * scale *
      (if p.single then 1 else Zero.F j k (((j*scale+u:ℕ):ℚ)/((j*scale:ℕ):ℚ))
      (((k*scale+v:ℕ):ℚ)/((k*scale:ℕ):ℚ))) ≤ (amount p h m q : ℚ) := by
  have hb : 0 < p.C p.L j := by rw [hC,hl]; exact Nat.choose_pos (by omega)
  simp only [amount,← hj, show p.L-j = k by omega, ← hu, ← hv]
  split
  · rw [mul_one,mul_comm _ (scale:ℚ),← mul_div_assoc,mul_comm (scale:ℚ),← Nat.cast_mul]
    exact ceil_correct _ _ hb
  · rw [hl] at *
    exact cost_bound _ _ _ _ _ _ hj' hk hb

def flow (X Y : List ℕ) (s : Bool) (d : ℕ) (I J U V : List ℕ) : ℚ :=
  ((Y.length.choose U.length:ℚ)/((X.length+Y.length).choose (I.length+U.length):ℚ)) *
    fee s d I J U V

def score (X Y : List ℕ) (s : Bool) (d : ℕ) (U V : List ℕ) : ℚ :=
  ((cuts X).map fun q => flow X Y s d q.1 q.2 U V).sum

theorem score_symm (X Y : List ℕ) (s : Bool) (d : ℕ) (hw : (X++Y).sum = order s)
    (U V : List ℕ) (hy : (U++V).Perm Y) :
    score X Y s d U V = score X Y s d V U := by
  rw [score,score,cuts_swap X (fun I J => flow X Y s d I J U V)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  have hx := cuts_perm hq
  have hxl := hx.length_eq
  have hyl := hy.length_eq
  rw [List.length_append] at hxl hyl
  have hv := hx.sum_eq
  have hu := hy.sum_eq
  rw [List.sum_append] at hv hu hw
  rw [flow,flow,fee_rev _ _ _ _ _ (by omega : q.2.sum+q.1.sum+(U.sum+V.sum)=order s),
    Nat.choose_symm_of_eq_add (show Y.length=U.length+V.length by omega),
    Nat.choose_symm_of_eq_add (show X.length+Y.length =
      q.2.length+U.length+(q.1.length+V.length) by omega)]

end NewSpider.Scores
