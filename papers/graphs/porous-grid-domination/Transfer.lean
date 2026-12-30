import Grid

/-! A certificate for a fixed window works on every sufficiently large
rectangle, independently of the two residue classes chosen. -/
namespace Grid
open Finset Kind

def rim (w h : ℕ) := (box w h).filter fun p =>
  p.1 = 0 ∨ p.1 + 1 = w ∨ p.2 = 0 ∨ p.2 + 1 = h

def layout (w h m a s t : ℕ) :=
  ((box w h).filter fun p => line a p % m = s) ∪
  ((rim w h).filter fun p => (p.1 + p.2) % 3 = t)

def shift (o q : Pt) : Pt := (o.1 + q.1, o.2 + q.2)

lemma shift_dist (g : Kind) (o p q : Pt) : dist g (shift o p) (shift o q) = dist g p q := by
  have hgap (u v : ℕ) : gap (o.1 + u) (o.1 + v) = gap u v := by unfold gap; omega
  have vgap (u v : ℕ) : gap (o.2 + u) (o.2 + v) = gap u v := by unfold gap; omega
  cases g <;> simp only [dist, shift, hgap, vgap]
  congr 1
  unfold gap
  omega

lemma phase {m k : ℕ} (hk : k < m) (a : ℕ) :
    ∃ b ∈ range m, ∀ y, y % m = b → (a + y) % m = k := by
  have hm : 0 < m := by omega
  refine ⟨(m - a % m + k) % m, mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
  intro y hy
  calc
    (a + y) % m = (a % m + y % m) % m := Nat.add_mod _ _ _
    _ = (a % m + (m - a % m + k)) % m := by rw [hy, Nat.add_mod_mod]
    _ = (k + m) % m := by have := Nat.mod_lt a hm; congr 1; omega
    _ = k := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hk]

lemma place {n r x : ℕ} (hn : 2*r+1 ≤ n) (hx : x < n) :
    ∃ o u, x = o+u ∧ u < 2*r+1 ∧ o+2*r < n ∧
    ∀ i, nearEnd r u i = true → o+i = 0 ∨ o+i+1 = n := by
  refine ⟨min (x-r) (n-(2*r+1)), x - min (x-r) (n-(2*r+1)), ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · intro i hi
    simp [nearEnd] at hi
    omega

lemma points_le (r d : ℕ) :
    (points r d : ℚ) ≤ 2 / (2 : ℚ)^d * 2^r := by
  unfold points
  split
  · rename_i h
    push_cast
    rw [show (2 : ℚ)^r = 2^d * 2^(r-d) by rw [← pow_add, Nat.add_sub_of_le h],
      ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  · simp only [Nat.cast_zero]
    exact mul_nonneg (div_nonneg (by norm_num) (by positivity)) (by positivity)

lemma total_le {r : ℕ} {g : Kind} {p : Pt} {D : Finset Pt}
    (h : 2^r ≤ ∑ q ∈ D, points r (dist g p q)) :
    (1 : ℚ) ≤ ∑ q ∈ D, (2 : ℚ) / 2 ^ dist g p q := by
  have h' : (2 : ℚ)^r ≤ ∑ q ∈ D, (points r (dist g p q) : ℚ) := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ (show (0 : ℚ) < 2^r by positivity)
  rw [one_mul, sum_mul]
  exact h'.trans (sum_le_sum fun q _ => points_le _ _)

theorem transfer {g : Kind} {r m a w h s t : ℕ} (cert : Windows g r m a)
    (hw : 2*r+1 ≤ w) (hh : 2*r+1 ≤ h) (hs : s < m) (ht : t < 3) :
    porous g w h (layout w h m a s t) := by
  constructor
  · exact union_subset (filter_subset _ _) ((filter_subset _ _).trans (filter_subset _ _))
  rintro ⟨x,y⟩ hp
  obtain ⟨ox,u,ex,hu,hx,bx⟩ := place hw (mem_box.mp hp).1
  obtain ⟨oy,v,ey,hv,hy,by'⟩ := place hh (mem_box.mp hp).2
  let o : Pt := (ox,oy)
  let z : Pt := (u,v)
  have hxy : (x,y) = shift o z := Prod.ext ex ey
  obtain ⟨b,hb,eb⟩ := phase hs (ox+a*oy)
  obtain ⟨c,hc,ec⟩ := phase ht (ox+oy)
  let L := localSet r m a b c z
  have hin : L.image (shift o) ⊆ layout w h m a s t := by
    intro q hq
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hq
    obtain ⟨hm,he⟩ := mem_filter.mp hp'
    obtain ⟨w',h'⟩ := mem_box.mp hm
    have bound : shift o p ∈ box w h := by simp only [mem_box, shift, o]; omega
    apply mem_union.mpr
    rcases he with hl | ⟨hn,hc'⟩
    · left
      apply mem_filter.mpr
      refine ⟨bound, ?_⟩
      rw [show line a (shift o p) = ox+a*oy + line a p by simp only [line,shift,o]; ring]
      exact eb _ hl
    · right
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨bound, ?_⟩, ?_⟩
      · simp only [Bool.or_eq_true, z] at hn
        rcases hn with hn | hn
        · exact (bx _ hn).elim Or.inl (fun h' => Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (by' _ hn))
      · simp only [shift, o]
        rw [show ox+p.1+(oy+p.2) = ox+oy+(p.1+p.2) by omega]
        exact ec _ hc'
  rw [hxy]
  apply total_le (r:=r)
  have lift : ∑ q ∈ L.image (shift o), points r (dist g (shift o z) q) =
      ∑ q ∈ L, points r (dist g z q) := by
    rw [sum_image]
    · simp only [shift_dist]
    · intro p _ q _ he
      simpa [shift, Prod.ext_iff] using he
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hin fun _ _ _ => Nat.zero_le _)
  rw [lift]
  exact cert z (mem_box.mpr ⟨hu,hv⟩) b hb c hc

lemma small_class (s : Finset Pt) (f : Pt → ℕ) (m : ℕ) (hm : 0 < m) :
    ∃ j < m, (s.filter (fun p => f p % m = j)).card ≤ s.card / m := by
  have hsum : s.card = ∑ j ∈ range m, (s.filter fun p => f p % m = j).card :=
    card_eq_sum_card_fiberwise (f:=fun p => f p % m) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hm))
  by_contra! h
  have hi := sum_lt_sum_of_nonempty (s:=range m) (nonempty_range_iff.mpr hm.ne')
    (f:=fun _ => s.card) (g:=fun j => (s.filter fun p => f p % m = j).card * m)
    (fun j hj => lt_of_not_ge (fun hh => not_le.mpr (h j (mem_range.mp hj)) ((Nat.le_div_iff_mul_le hm).mpr hh)))
  rw [← sum_mul, ← hsum, sum_const_nat (m:=s.card) (by intros; rfl), card_range, Nat.mul_comm] at hi
  exact lt_irrefl _ hi

lemma rim_card {w h : ℕ} (hw : 2 ≤ w) (hh : 2 ≤ h) :
    (rim w h).card ≤ 2*w + 2*h - 4 := by
  let I := (range (w-2)).image (fun x => x+1)
  have hi : I.card ≤ w-2 := card_image_le.trans (le_of_eq (card_range _))
  have sub : rim w h ⊆ ({0,w-1} ×ˢ range h) ∪ (I ×ˢ ({0,h-1} : Finset ℕ)) := by
    rintro ⟨x,y⟩ hp
    simp only [rim,mem_filter,mem_box] at hp
    simp only [mem_union, mem_product, mem_insert, mem_singleton, mem_range]
    by_cases he : x = 0 ∨ x = w-1
    · exact Or.inl ⟨he, hp.1.2⟩
    right
    refine ⟨mem_image.mpr ⟨x-1,mem_range.mpr (by omega),by omega⟩, ?_⟩
    omega
  have hU := (card_le_card sub).trans (card_union_le _ _)
  have cp (x : ℕ) (hx : 2 ≤ x) : ({0,x-1} : Finset ℕ).card = 2 := by
    rw [card_insert_of_not_mem (by simp; omega),card_singleton]
  rw [card_product,card_product,cp w hw,cp h hh,card_range] at hU
  omega

theorem rectangle {g : Kind} {r m a : ℕ} (cert : Windows g r m a) (hm : 0 < m)
    (hr : 0 < r) (w h : ℕ) (hw : 2*r+1 ≤ w) (hh : 2*r+1 ≤ h) :
    ∃ D, porous g w h D ∧ D.card ≤ w*h/m + (2*w+2*h-4)/3 := by
  obtain ⟨s,hs,cs⟩ := small_class (box w h) (line a) m hm
  obtain ⟨t,ht,ct⟩ := small_class (rim w h) (fun p => p.1+p.2) 3 (by decide)
  refine ⟨_, transfer cert hw hh hs ht, ?_⟩
  apply (card_union_le _ _).trans
  simp only [box, card_product, card_range] at cs
  exact Nat.add_le_add cs (ct.trans (Nat.div_le_div_right (rim_card (by omega) (by omega))))

end Grid
