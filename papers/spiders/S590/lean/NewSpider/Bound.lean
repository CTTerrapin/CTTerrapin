import NewSpider.Charge
import NewSpider.Hull

/-! # From a group of partitions to one family of integer rows -/
namespace NewSpider.Scores
open DP G45

theorem good_project : ValidProject project := ⟨project_size,project_bound⟩

def shift (p : Params) (x : ℕ) := (x-p.d)/p.step

structure Node (xs : Blocks) (Y : List ℕ) (p : Params) : Prop where
  comb : p.C = Nat.choose
  hl : p.L = (fixed xs).length + Y.length
  hm : p.m = Y.length
  hs : 0 < p.step
  hd : 0 < p.d
  ko : p.known = (fixed xs).sum
  hu : p.upper = ((fixed xs).map high).sum
  hw : (fixed xs ++ Y).sum = order p.single
  dx : ∀ x ∈ Y, ∃ u, x = p.d + p.step*u
  he : ex (shift p) Y = p.E

variable {p : Params} {xs : Blocks} {Y : List ℕ}

theorem shape (U : List ℕ) (hs : 0 < p.step)
    (hx : ∀ x ∈ U, ∃ u, x = p.d + p.step*u) :
    U.sum = U.length*p.d + p.step*ex (shift p) U := by
  induction U with
  | nil => simp [ex]
  | cons x U ih =>
    obtain ⟨u,hu⟩ := hx x List.mem_cons_self
    specialize ih (fun _ h => hx _ (List.mem_cons_of_mem _ h))
    have he : ex (shift p) (x::U) = u + ex (shift p) U := by
      simp [ex,shift,hu,Nat.mul_div_cancel_left _ hs]
    rw [List.sum_cons,ih,he,List.length_cons,Nat.succ_mul,Nat.mul_add]
    omega

theorem make_node {s : Bool} {d m step : ℕ} (hd : 0 < d) (hs : 0 < step)
    (hm : Y.length = m) (hw : (fixed xs ++ Y).sum = order s)
    (dx : ∀ x ∈ Y, ∃ u, x = d + step*u) :
    Node xs Y (params Nat.choose s xs d m step) := by
  let p := params Nat.choose s xs d m step
  refine ⟨rfl,by simp [params,width_eq,hm],hm.symm,hs,hd,weight_eq _,upper_eq _,hw,dx,?_⟩
  have he := shape (p := p) Y hs dx
  change Y.sum = Y.length*d + step*ex (shift p) Y at he
  rw [List.sum_append] at hw
  change ex (shift p) Y = (order s - weight xs - d*m) / step
  rw [weight_eq,← hw,Nat.add_sub_cancel_left,he,hm,mul_comm m,Nat.add_sub_cancel_left,
    Nat.mul_div_cancel_left _ hs]

theorem Node.prefix (n : Node xs Y p) {U V : List ℕ} (hy : (U++V).Perm Y) :
    U.sum = U.length*p.d+p.step*ex (shift p) U ∧ ex (shift p) U ≤ p.E := by
  have ht := ex_split hy (shift p)
  rw [n.he] at ht
  refine ⟨shape U n.hs ?_,by omega⟩
  intro x hx
  exact n.dx _ (hy.mem_iff.mp (List.mem_append.mpr (.inl hx)))

theorem Node.early (n : Node xs Y p) (U V : List ℕ) (hy : (U++V).Perm Y)
    (ht : U.length < first p) : score (fixed xs) Y p.single p.d U V = 0 := by
  have h := Nat.mul_lt_mul_of_pos_right ht n.hd
  have hv : first p * p.d ≤ 577 - p.known - p.step*p.E + p.d - 1 :=
    Nat.div_mul_le_self _ _
  have hl : 0 < first p := by omega
  have hg := Nat.mul_le_mul_right p.d hl
  have ha := Nat.mul_le_mul_right p.d (Nat.succ_le_of_lt ht)
  rw [Nat.succ_mul] at ha
  obtain ⟨he,ht'⟩ := n.prefix hy
  have := Nat.mul_le_mul_left p.step ht'
  rw [n.ko] at hv
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  have hq' := (cuts_perm hq).sum_eq
  rw [List.sum_append] at hq'
  have hnot : q.1.sum + U.sum ∉ targets p.single := by
    intro ht
    have := target_bounds ht
    omega
  simp [flow,fee,hnot]

theorem Node.weighted (n : Node xs Y p) {U V I J : List ℕ} (hy : (U++V).Perm Y)
    (hx : (I,J) ∈ cuts (fixed xs)) (mult k : ℕ) :
    (k:ℚ) * ((mult:ℚ)*scale*flow (fixed xs) Y p.single p.d I J U V) ≤
      credit p U.length mult (ex (shift p) U)
        ⟨I.length,I.sum,(I.map high).sum,k⟩ := by
  obtain ⟨he,_⟩ := n.prefix hy
  have hxp : (I++J).Perm (fixed xs) := cuts_perm hx
  have hX := hxp.length_eq
  have hY := hy.length_eq
  rw [List.length_append] at hX hY
  have hl : p.L = (I.length+U.length)+(J.length+V.length) := by rw [n.hl];omega
  have hr : p.upper-(I.map high).sum=(J.map high).sum := by
    rw [n.hu,← (hxp.map high).sum_eq,List.map_append,List.sum_append,Nat.add_sub_cancel_left]
  have hm : p.m-U.length = V.length := by rw [n.hm];omega
  have hmem : I.sum+U.length*p.d+p.step*ex (shift p) U = I.sum+U.sum := by rw [he,add_assoc]
  simp only [credit,hmem,flow,fee]
  split
  · next ht =>
    have h₀ := target_bounds ht
    have hw := n.hw
    have hu := hxp.sum_eq
    have hv := hy.sum_eq
    rw [List.sum_append] at hw hu hv
    have hn : 1169 ≤ order p.single := by unfold order;split <;> decide
    have hj : 0 < I.length+U.length := by
      by_contra! h
      have hi : I = [] := List.length_eq_zero_iff.mp (by omega)
      have he : U = [] := List.length_eq_zero_iff.mp (by omega)
      simp [hi,he] at h₀
    have hk : 0 < J.length+V.length := by
      by_contra! h
      have hi : J = [] := List.length_eq_zero_iff.mp (by omega)
      have he : V = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hi,List.sum_nil] at hu
      rw [he,List.sum_nil] at hv
      omega
    refine le_trans (le_of_eq ?_) (amount_bound p U.length mult
      ⟨I.length,I.sum,(I.map high).sum,k⟩ _ _ ((I.map high).sum+U.length*high (max 4 p.d))
        ((J.map high).sum+V.length*high (max 4 p.d)) rfl hl hj hk rfl (by simp [hr,hm]) n.comb)
    simp only [mark,if_neg hj.ne',if_neg hk.ne',Nat.cast_mul,n.comb,n.hm,n.hl]
    ring
  · simp

theorem Node.total (n : Node xs Y p) {U V : List ℕ} (hy : (U++V).Perm Y)
    (mult : ℕ) :
    (mult:ℚ)*scale*score (fixed xs) Y p.single p.d U V ≤
      ((picks Nat.choose 593 xs).map (credit p U.length mult (ex (shift p) U))).sum := by
  rw [score,← List.sum_map_mul_left]
  apply group_bound 593 xs
    (fun I J => (mult:ℚ)*scale*flow (fixed xs) Y p.single p.d I J U V)
  · intro I I' J J' hi hj
    simp only [flow,hi.length_eq,fee_perm p.single p.d U V hi hj]
  · intro I J _ hb
    have hh : I.sum+U.sum ∉ targets p.single := by
      intro hl; have := target_bounds hl; omega
    simp [flow,fee,hh]
  · exact fun _ _ hx _ k => n.weighted hy hx mult k

end NewSpider.Scores
