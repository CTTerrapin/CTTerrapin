import Local
import Transfer
import Walk

/-!
# A second proof using only centered local certificates

A full band around the perimeter costs more centers, but it lets the proof
avoid the large evaluation over all boundary positions and phases.
-/
namespace Grid
open Finset Kind

private def axis (n r : ℕ) := (range (n-2*r)).image (fun i => i+r)

private lemma axis_mem {n r i : ℕ} :
    i ∈ axis n r ↔ r ≤ i ∧ i+r < n := by
  simp only [axis, mem_image, mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · intro he
    exact ⟨i-r,by omega,by omega⟩

private def core (n r : ℕ) := axis n r ×ˢ axis n r

private lemma core_mem {n r x y : ℕ} :
    (x,y) ∈ core n r ↔ (r ≤ x ∧ x+r < n) ∧ (r ≤ y ∧ y+r < n) := by
  simp only [core,mem_product,axis_mem]

private lemma core_sub (n r : ℕ) : core n r ⊆ box n n := by
  rintro ⟨x,y⟩ hy
  rw [core_mem] at hy
  rw [mem_box]
  dsimp
  omega

private lemma border_size {n r : ℕ} (hn : 2*r ≤ n) :
    (box n n \ core n r).card ≤ 4*r*n := by
  have hax : (axis n r).card = n-2*r := by
    unfold axis
    rw [card_image_of_injective _ (fun i j he => Nat.add_right_cancel he), card_range]
  have h := card_sdiff_add_card_eq_card (core_sub n r)
  rw [show (core n r).card = (n-2*r)*(n-2*r) by rw [core,card_product,hax],
      show (box n n).card = n*n by rw [box,card_product,card_range]] at h
  have e : n-2*r+2*r=n := by omega
  calc
    _ ≤ (box n n \ core n r).card + 4*r*r := Nat.le_add_right _ _
    _ = 4*r*n := by
      have h1 := congrArg (fun z : ℕ => z*z) e
      dsimp at h1
      nlinarith [congrArg (fun z : ℕ => z*r) e]

theorem full_band {g : Kind} {r m a n : ℕ} (cert : InteriorTest g r m a)
    (hm : 0 < m) (hn : 2*r ≤ n) :
    ∃ D, porous g n n D ∧ m*D.card ≤ n*n + 4*r*m*n := by
  obtain ⟨s,hs,cs⟩ := small_class (box n n) (line a) m hm
  let A := (box n n).filter fun p => line a p % m = s
  let T := box n n \ core n r
  let D := A ∪ T
  refine ⟨D, ⟨union_subset (filter_subset _ _) sdiff_subset, ?_⟩, ?_⟩
  · rintro ⟨x,y⟩ hp
    by_cases inside : (x,y) ∈ core n r
    · obtain ⟨⟨x0,x1⟩,y0,y1⟩ := core_mem.mp inside
      let o : Pt := (x-r,y-r)
      have eq : (x,y) = shift o (r,r) := by simp only [shift,o,Prod.mk.injEq]; omega
      obtain ⟨b,hb,eb⟩ := phase hs (line a o)
      obtain ⟨L,sub,mod,score⟩ := cert b hb
      have hin : L.image (shift o) ⊆ D := by
        intro z hz
        obtain ⟨p,hp',rfl⟩ := mem_image.mp hz
        apply mem_union.mpr
        left
        refine mem_filter.mpr ⟨?_,?_⟩
        · obtain ⟨hi,hj⟩ := mem_box.mp (sub hp')
          simp only [mem_box,shift,o]
          omega
        · rw [show line a (shift o p) = line a o + line a p by simp only [shift,line]; ring]
          exact eb _ (mod p hp')
      rw [eq]
      apply total_le (r:=r)
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hin fun _ _ _ => Nat.zero_le _)
      rw [sum_image]
      · simpa only [shift_dist] using score
      · intro p _ q _ he
        simpa [shift,Prod.ext_iff] using he
    · have hd : (x,y) ∈ D := mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hp,inside⟩))
      apply total_le (r:=0)
      have hv := single_le_sum (f:=fun q => points 0 (dist g (x,y) q))
        (fun _ _ => Nat.zero_le _) hd
      apply le_trans _ hv
      cases g <;> simp [dist,points,gap,add_comm]
  · have hA : m*A.card ≤ n*n := by
      rw [Nat.mul_comm]
      rw [box,card_product,card_range] at cs
      exact (Nat.le_div_iff_mul_le hm).mp cs
    have hT : T.card ≤ 4*r*n := border_size hn
    calc
      _ ≤ m*(A.card+T.card) := Nat.mul_le_mul_left _ (card_union_le _ _)
      _ = m*A.card + m*T.card := by ring
      _ ≤ n*n + m*(4*r*n) := Nat.add_le_add hA (Nat.mul_le_mul_left _ hT)
      _ = _ := by ring

theorem large_king {n : ℕ} (hn : 12000 ≤ n) :
    ∃ D, porous king n n D ∧ 233095033018 * D.card < 10000000000 * (n*n) ∧
      23 * D.card < n*n := by
  obtain ⟨D,hD,hc⟩ := full_band kingInterior (by decide) (n:=n) (by omega)
  exact ⟨D,hD,by nlinarith,by nlinarith⟩

theorem large_slant {n : ℕ} (hn : 12000 ≤ n) :
    ∃ D, porous slant n n D ∧ 197344975348 * D.card < 10000000000 * (n*n) ∧
      19 * D.card < n*n := by
  obtain ⟨D,hD,hc⟩ := full_band slantInterior (by decide) (n:=n) (by omega)
  exact ⟨D,hD,by nlinarith,by nlinarith⟩

#print axioms full_band
#print axioms large_king
#print axioms large_slant

end Grid
