import NewSpider.Hull
import NewSpiderExec.Parity

/-!
# Supporting lines for the two-colour deletion bound

After moving left on an edge of slope s, subsequent edges have slope at
least s. At each current vertex, a line of slope s bounds all points to
the right, including points already passed. The next edge slope bounds the
allowable slope from above. Taking the smaller next slope therefore gives
a supporting line for both colours, with separate intercepts.
-/
namespace NewSpider
namespace Parity
open Hull

variable {a b : Array Nat} {o e n t x y u v w r : Nat} {xs ys us vs : List Nat}
  {l s : ℚ}

def Cap (a : Array Nat) (y : Nat) (ys : List Nat) (s : ℚ) : Prop :=
  ∀ x xs, ys = x::xs → s ≤ (chord a x y).b

structure State (a : Array Nat) (t y : Nat) (ys : List Nat) (l : ℚ) : Prop where
  top : y ≤ t
  good : Good a t (y::ys)
  right : ∀ i, y ≤ i → i ≤ t → P a i ≤ P a y + l*((i:ℚ)-y)
  cap : Cap a y ys l

theorem State.lt (st : State a t y (x::xs) l) : x < y := by
  cases st.good with
  | step h _ _ => exact h

theorem State.flat (st : State a t y [] l) : y = 0 := by
  cases st.good
  rfl

theorem State.raise (st : State a t y ys l) (hl : l ≤ s) (hc : Cap a y ys s) :
    State a t y ys s := by
  refine ⟨st.top, st.good, ?_, hc⟩
  intro i hi hit
  exact (st.right i hi hit).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (by exact_mod_cast hi))) _)

theorem State.support (st : State a t y ys s) :
    ∀ i, i ≤ t → P a i ≤ P a y - s*y + s*i := by
  intro i hi
  by_cases hyi : y ≤ i
  · linarith only [st.right i hyi hi]
  cases ys with
  | nil => exact False.elim (hyi (by rw [st.flat]; omega))
  | cons x xs =>
    have hs := st.cap x xs rfl
    have hxy := st.lt
    cases st.good with
    | step _ major _ =>
      have h := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr
        (show (i:ℚ) ≤ y by exact_mod_cast le_of_not_ge hyi))
      have ev := chord_right a hxy
      have hm := major i hi
      unfold Line.atN at ev hm
      linarith only [ev, hm, h]

theorem State.pop (st : State a t y (x::xs) l) :
    State a t x xs (chord a x y).b := by
  have hxy := st.lt
  have hyt := st.top
  cases st.good with
  | step _ major tail =>
    refine ⟨hxy.le.trans hyt, tail, ?_, ?_⟩
    · intro i _ hit
      have ev := chord_left a hxy
      have hm := major i hit
      unfold Line.atN at ev hm
      linarith only [ev,hm]
    · rintro z zs rfl
      cases tail with
      | step hzx major' _ =>
        have hx := chord_right a hzx
        have hy := major' y hyt
        have h1 := chord_left a hxy
        have h2 := chord_right a hxy
        unfold Line.atN at hx hy h1 h2
        apply (mul_le_mul_right (qpos hxy)).mp
        linarith only [hx,hy,h1,h2]

theorem chooseA_iff (hxy : x < y) (huv : u < v) :
    chooseA a b y (x::xs) v (u::us) = true ↔
      (chord a x y).b ≤ (chord b u v).b := by
  simp only [chooseA, decide_eq_true_eq, chord, div_le_div_iff₀ (qpos hxy) (qpos huv)]
  have ht : (ordinate a y * (v-u) + ordinate b u * (y-x) ≤
      ordinate b v * (y-x) + ordinate a x * (v-u)) ↔
      (P a y * ((v-u:Nat):ℚ) + P b u * ((y-x:Nat):ℚ) ≤
      P b v * ((y-x:Nat):ℚ) + P a x * ((v-u:Nat):ℚ)) := by
    unfold P
    norm_cast
  rw [ht, Nat.cast_sub huv.le, Nat.cast_sub hxy.le]
  constructor <;> intro h <;> linarith only [h]

theorem cap_left (ha : State a t y ys l) (hb : State b t v vs l)
    (hc : chooseA a b y ys v vs = true) :
    ∃ x xs, ys = x::xs ∧ Cap b v vs (chord a x y).b := by
  cases ys with
  | nil => simp [chooseA] at hc
  | cons x xs =>
    refine ⟨x,xs,rfl,?_⟩
    rintro u us rfl
    exact (chooseA_iff ha.lt hb.lt).mp hc

theorem cap_right (ha : State a t y ys l) (hb : State b t v vs l)
    (hp : ¬ (ys.isEmpty && vs.isEmpty) = true)
    (hc : ¬ chooseA a b y ys v vs = true) :
    ∃ u us, vs = u::us ∧ Cap a y ys (chord b u v).b := by
  cases vs with
  | nil => cases ys <;> simp [chooseA] at hc hp
  | cons u us =>
    refine ⟨u,us,rfl,?_⟩
    rintro x xs rfl
    exact le_of_not_ge (fun h => hc ((chooseA_iff ha.lt hb.lt).mpr h))

/-- Weighted line bound at total abscissa w, with a common slope. -/
def Joint (a b : Array Nat) (o e t w q : Nat) : Prop :=
  ∃ A B S : ℚ, (∀ i : Nat, i ≤ t → P a i ≤ A + S*i) ∧
    (∀ i : Nat, i ≤ t → P b i ≤ B + S*i) ∧
    o*A + e*B + S*w ≤ ((o:ℚ)+e)*q

theorem Joint.swap {q : Nat} (h : Joint b a e o t w q) :
    Joint a b o e t w q := by
  obtain ⟨B,A,S,hb,ha,hm⟩ := h
  exact ⟨A,B,S,ha,hb,by linarith only [hm]⟩

theorem halt_bound (ha : State a t y (x::xs) l) (hb : State b t v vs l)
    (hh : 0 < o+e) (hc : Cap b v vs (chord a x y).b)
    (hw : o*y + e*v = w+r) (hr : r ≤ o*(y-x)) :
    Joint a b o e t w (halt a b o e r x y v) := by
  let S := (chord a x y).b
  have hl : l ≤ S := ha.cap x xs rfl
  have hca : Cap a y (x::xs) S := by
    rintro z zs h
    have hz : x = z := (List.cons.inj h).1
    subst z
    exact le_rfl
  refine ⟨P a y - S*y, P b v - S*v, S, (ha.raise hl hca).support,
    (hb.raise hl hc).support, ?_⟩
  have hxy := ha.lt
  have hn : (o*(y-x)-r)*ordinate a y + r*ordinate a x + e*(y-x)*ordinate b v ≤
      ((o+e)*(y-x))*halt a b o e r x y v :=
    ceil_bound _ _ (Nat.mul_pos hh (Nat.sub_pos_of_lt hxy))
  have hq : ((o*(y-x)-r:Nat):ℚ)*P a y + (r:ℚ)*P a x +
      (e:ℚ)*((y-x:Nat):ℚ)*P b v ≤
      (((o:ℚ)+e)*((y-x:Nat):ℚ))*(halt a b o e r x y v:ℚ) := by
    unfold P
    exact_mod_cast hn
  rw [Nat.cast_sub hr, Nat.cast_mul, Nat.cast_sub hxy.le] at hq
  have hwq : (o:ℚ)*y + (e:ℚ)*v = (w:ℚ)+r := by exact_mod_cast hw
  have hs : S*((y:ℚ)-x) = P a y - P a x := div_mul_cancel₀ _ (qpos hxy).ne'
  apply (mul_le_mul_right (qpos hxy)).mp
  calc
    _ = ((o:ℚ)*P a y + (e:ℚ)*P b v - S*r)*((y:ℚ)-x) := by
      congr 1
      linarith only [congrArg (fun z => S*z) hwq]
    _ = ((o:ℚ)*((y:ℚ)-x)-r)*P a y + (r:ℚ)*P a x +
        (e:ℚ)*((y:ℚ)-x)*P b v := by
      linarith only [congrArg (fun z => z*(r:ℚ)) hs]
    _ ≤ _ := hq
    _ = _ := by ring

theorem initial_bound (ha : State a t y [] l) (hb : State b t v [] l)
    (hh : 0 < o+e) (hw : o*y + e*v = w+r) : Joint a b o e t w (initial a b o e) := by
  have hy := ha.flat
  have hv := hb.flat
  subst y v
  simp only [Nat.mul_zero, Nat.zero_add] at hw
  have hw0 : w = 0 := by omega
  subst w
  refine ⟨P a 0 - l*0, P b 0 - l*0, l, by simpa using ha.support,
    by simpa using hb.support, ?_⟩
  have hn : o*ordinate a 0 + e*ordinate b 0 ≤ (o+e)*initial a b o e :=
    ceil_bound _ _ hh
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, P]
  exact_mod_cast hn

theorem advance (ha : State a t y (x::xs) l) (hb : State b t v vs l)
    (hh : 0 < o+e) (hc : Cap b v vs (chord a x y).b)
    (hw : o*y + e*v = w+r) (hf : y+v < n+1)
    (next : Nat → Nat → List Nat → Nat)
    (ih : ∀ {l' r' x' xs'}, State a t x' xs' l' → State b t v vs l' →
      o*x' + e*v = w+r' → x'+v < n → Joint a b o e t w (next r' x' xs')) :
    Joint a b o e t w
      (if r ≤ o*(y-x) then halt a b o e r x y v else next (r-o*(y-x)) x xs) := by
  split
  · exact halt_bound ha hb hh hc hw ‹_›
  · rename_i hr
    have hx := ha.lt
    apply ih ha.pop (hb.raise (ha.cap x xs rfl) hc)
    · rw [Nat.mul_sub] at hr ⊢
      have := Nat.mul_le_mul_left o hx.le
      omega
    · omega

theorem seek_bound (ha : State a t y ys l) (hb : State b t v vs l)
    (hh : 0 < o+e) (hw : o*y + e*v = w+r) (hf : y+v < n) :
    Joint a b o e t w (seek a b o e n r y ys v vs) := by
  induction n generalizing y ys v vs r l with
  | zero => omega
  | succ n ih =>
    rw [seek]
    split
    · rename_i hp
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hp
      obtain ⟨rfl,rfl⟩ := hp
      exact initial_bound ha hb hh hw
    · rename_i hp
      split
      · rename_i hc
        obtain ⟨x,xs,rfl,hc'⟩ := cap_left ha hb hc
        exact advance ha hb hh hc' hw hf (fun r' x' xs' => seek a b o e n r' x' xs' v vs)
          (fun ha' hb' hw' hf' => ih ha' hb' hw' hf')
      · rename_i hc
        obtain ⟨u,us,rfl,hc'⟩ := cap_right ha hb hp hc
        apply Joint.swap
        apply advance hb ha (by omega : 0 < e+o) hc'
          (by omega : e*v + o*y = w+r) (by omega : v+y < n+1)
          (fun r' u' us' => seek a b o e n r' y ys u' us')
        intro l' r' u' us' hb' ha' hw' hf'
        exact Joint.swap (ih ha' hb' (by omega) (by omega))

theorem start_cap (a : Array Nat) (t : Nat) (ys : List Nat)
    (hl : l ≤ (chord a (ys.headD 0) t).b) (hg : Good a t (t::ys)) :
    State a t t ys l := by
  refine ⟨le_rfl, hg, ?_, ?_⟩
  · intro i hi hj
    have : i = t := by omega
    simp [this]
  · rintro x xs rfl
    exact hl

theorem start_bound (ha : Ready a (t+1) ys) (hb : Ready b (t+1) vs) (hh : 0 < o+e) :
    Joint a b o e t ((o+e-1)*t)
      (seek a b o e (t+t+1) t t ys.tail t vs.tail) := by
  obtain ⟨hya,hga⟩ := ha
  obtain ⟨hvb,hgb⟩ := hb
  obtain ⟨xs,rfl⟩ := List.head?_eq_some_iff.mp hya
  obtain ⟨us,rfl⟩ := List.head?_eq_some_iff.mp hvb
  let s := (chord a (xs.headD 0) t).b
  let q := (chord b (us.headD 0) t).b
  refine seek_bound (start_cap a t xs (min_le_left s q) hga)
    (start_cap b t us (min_le_right s q) hgb) hh ?_ (Nat.lt_succ_self _)
  rw [← Nat.add_mul, ← Nat.succ_mul, show (o+e-1).succ = o+e by omega]

theorem loop_size (a b : Array Nat) (o e n : Nat) (xs us : List Nat) (out : Array Nat) :
    (loop a b o e n xs us out).size = out.size + n := by
  induction n generalizing xs us out with
  | zero => rfl
  | succ n ih => rw [loop, ih, Array.size_push]; omega

theorem loop_bound (hh : 0 < o+e) (n : Nat) (xs us : List Nat) (out : Array Nat)
    (ha : Ready a out.size xs) (hb : Ready b out.size us)
    (ho : ∀ i, i < out.size → Joint a b o e i ((o+e-1)*i) (ordinate out i)) :
    ∀ i, i < (loop a b o e n xs us out).size →
      Joint a b o e i ((o+e-1)*i) (ordinate (loop a b o e n xs us out) i) := by
  induction n generalizing xs us out with
  | zero => exact ho
  | succ n ih =>
    rw [loop]
    apply ih
    · rw [Array.size_push]
      exact ha.next
    · rw [Array.size_push]
      exact hb.next
    intro i hi
    rw [Array.size_push] at hi
    by_cases hio : i = out.size
    · subst i
      simp only [ordinate, Array.getElem?_push, if_true, Option.getD_some]
      exact start_bound ha.next hb.next hh
    · simp only [ordinate, Array.getElem?_push, if_neg hio]
      exact ho i (by omega)

end Parity

theorem mix_size (o e n : Nat) (a b : Array Nat) : (mix o e n a b).size = n := by
  rw [mix, Parity.loop_size]
  exact Nat.zero_add _

/-- The input rows are read with zero extension. The two line inequalities
hold even when the corresponding colour has multiplicity zero. -/
theorem mix_bound {o e n t : Nat} (hh : 0 < o+e) (a b : Array Nat) (ht : t < n) :
    ∃ A B S : ℚ, (∀ i : Nat, i ≤ t → (a[i]?.getD 0 : ℚ) ≤ A+S*i) ∧
      (∀ i : Nat, i ≤ t → (b[i]?.getD 0 : ℚ) ≤ B+S*i) ∧
      o*A+e*B+S*((o:ℚ)+e-1)*t ≤ ((o:ℚ)+e)*((mix o e n a b)[t]?.getD 0 : ℚ) := by
  have ht' : t < (mix o e n a b).size := by rw [mix_size]; exact ht
  have h : Parity.Joint a b o e t ((o+e-1)*t) (Hull.ordinate (mix o e n a b) t) :=
    Parity.loop_bound hh n [] [] (Array.mkEmpty n) rfl rfl
      (fun i hi => by exact absurd hi (Nat.not_lt_zero i)) t ht'
  obtain ⟨A,B,S,ha,hb,hm⟩ := h
  rw [Nat.cast_mul, Nat.cast_sub hh, Nat.cast_one, Nat.cast_add, ← mul_assoc S] at hm
  exact ⟨A,B,S,ha,hb,hm⟩

end NewSpider
