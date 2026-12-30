import NewSpider.OneBounds
import NewSpider.Bridge
import ShortExec.Zero

/-! # Invariants of the traversal with no singleton parts -/
namespace NewSpider
open G45

theorem mult_perm {M Y : List ℕ} (hp : M.Perm Y) : mult M = mult Y := by
  induction hp with
  | nil => rfl
  | cons a hp ih => rw [mult,mult,hp.count_eq,ih]
  | swap a b Y =>
    by_cases h : a = b
    · subst a; rfl
    · simp [mult,List.count_cons,h,Ne.symm h]; ring
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem D_perm {M Y : List ℕ} (hp : M.Perm Y) (f : Poly) : D M f = D Y f := by
  rw [D,D,mult_perm hp,Multiset.coe_eq_coe.mpr hp]

theorem balance_perm {M Y : List ℕ} (hp : M.Perm Y) : balance M = balance Y := by
  have he (s : ℕ) : cut s M = cut s Y := by
    rw [← D_pair M _ s hp.sum_eq,← D_pair Y _ s rfl,D_perm hp]
  simp only [balance,pathD,hp.sum_eq,D_perm hp,he]

namespace ZeroSearch
open OneSearch

def Sound (test : Test) : Prop :=
  ∀ par jump xs d m (Y : List ℕ), 3 ≤ d → 1 ≤ jump → (par = true → jump = 1) →
    Y.length = m → (∀ x ∈ Y, ∃ u, x = d + jump*u) →
    (fixed xs ++ Y).sum = 1170 → 2 ≤ (fixed xs ++ Y).length →
    (∀ x ∈ fixed xs, 2 ≤ x) →
    test par jump xs d m (cap xs m) = true → 0 ≤ balance (fixed xs ++ Y)

structure Node (xs : Blocks) (d m : ℕ) (Y : List ℕ) : Prop where
  gap : 3 ≤ d
  len : Y.length = m
  low : ∀ x ∈ Y, d ≤ x
  wt : (fixed xs ++ Y).sum = 1170
  many : 2 ≤ (fixed xs ++ Y).length
  known : ∀ x ∈ fixed xs, 2 ≤ x

variable {test : Test} {xs : Blocks} {d m : ℕ} {Y : List ℕ}

theorem Node.total (h : Node xs d m Y) : weight xs + Y.sum = 1170 := by
  rw [weight_eq,← List.sum_append,h.wt]

theorem Node.takeOne (h : Node xs d m Y) {x : ℕ} {Z : List ℕ} (hp : Y.Perm (x::Z)) :
    Node ((x,1)::xs) d (m-1) Z := by
  have he : (fixed xs ++ Y).Perm (fixed ((x,1)::xs) ++ Z) :=
    (hp.append_left _).trans List.perm_middle
  have hl := hp.length_eq
  rw [List.length_cons,h.len] at hl
  refine ⟨h.gap,by omega,fun a ha => h.low _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ ha)),
    he.sum_eq.symm.trans h.wt, h.many.trans_eq he.length_eq,?_⟩
  change ∀ a ∈ x::fixed xs, 2 ≤ a
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · exact (le_trans (by decide : 2 ≤ 3) h.gap).trans (h.low a (hp.mem_iff.mpr List.mem_cons_self))
  · exact h.known a ha

theorem Node.transferOne (_h : Node xs d m Y) {x : ℕ} {Z : List ℕ}
    (hp : Y.Perm (x::Z)) :
    balance (fixed xs ++ Y) = balance (fixed ((x,1)::xs) ++ Z) :=
  balance_perm ((hp.append_left _).trans List.perm_middle)

theorem Node.range (h : Node xs d m Y) {x : ℕ} (hx : x ∈ Y) :
    x ≤ 1170 - weight xs - (m-1)*d ∧ (m = 1 → weight xs + x = 1170) := by
  have hp := List.perm_cons_erase hx
  have hw := h.total
  rw [hp.sum_eq,List.sum_cons] at hw
  have hh := h.takeOne hp
  have hm := min_weight d (Y.erase x) hh.low
  rw [hh.len,Nat.mul_comm] at hm
  refine ⟨by omega,fun e => ?_⟩
  have he : (Y.erase x).length = 0 := by rw [hh.len,e]
  rw [List.length_eq_zero_iff.mp he,List.sum_nil] at hw
  omega

theorem Node.mem_candidates (h : Node xs d m Y) {x p : ℕ} (hx : x ∈ Y) (hp : x % p ≠ 0) :
    x ∈ candidates xs d m p := by
  have ha := (h.range hx).1
  have hb := h.low x hx
  exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨x-d, by omega, by rw [Nat.one_mul]; omega⟩,
    bne_iff_ne.mpr hp⟩

theorem lattice_sum (d jump : ℕ) (Y : List ℕ) (hy : ∀ x ∈ Y, ∃ u, x = d + jump*u) :
    ∃ n, Y.sum = d*Y.length + jump*n := by
  induction Y with
  | nil => exact ⟨0,by simp⟩
  | cons a Y ih =>
    obtain ⟨n,hn⟩ := ih (fun x hx => hy x (List.mem_cons_of_mem _ hx))
    obtain ⟨u,hu⟩ := hy a List.mem_cons_self
    refine ⟨u+n,?_⟩
    rw [List.sum_cons,List.length_cons,hn,hu]
    ring

theorem check_sound (hs : Sound test) (h : Node xs d m Y)
    {par : Bool} {jump : ℕ} (hj : 1 ≤ jump) (hpar : par = true → jump = 1)
    (hy : ∀ x ∈ Y, ∃ u, x = d + jump*u) (ht : check test par jump xs d m = true) :
    0 ≤ balance (fixed xs ++ Y) := by
  obtain ⟨n,hn⟩ := lattice_sum d jump Y hy
  have he : 1170 - weight xs = Y.sum := by have := h.total; omega
  rw [h.len] at hn
  have hz : m = 0 → Y.sum = 0 := by
    intro h0
    rw [List.length_eq_zero_iff.mp (h.len.trans h0),List.sum_nil]
  have hm : (Y.sum - d*m) % jump = 0 := by rw [hn,Nat.add_sub_cancel_left,Nat.mul_mod_right]
  simp only [check,he,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at ht
  rcases ht with ((⟨h0,hn⟩|h0)|h0)|ht
  · exact (hn (hz h0)).elim
  · omega
  · contradiction
  · exact hs _ _ _ _ _ Y h.gap hj hpar h.len hy h.wt h.many h.known ht

theorem plain (hs : Sound test) (h : Node xs d m Y) {par : Bool}
    (ht : check test par 1 xs d m = true) : 0 ≤ balance (fixed xs ++ Y) := by
  apply check_sound hs h (by decide : 1 ≤ 1) (fun _ => rfl) _ ht
  intro x hx
  exact ⟨x-d,by rw [Nat.one_mul,Nat.add_sub_of_le (h.low x hx)]⟩

theorem rounded (d p x : ℕ) (hp : 0 < p) (hd : d ≤ x) (hx : x % p = 0) :
    d ≤ ((d+p-1)/p)*p ∧ ∃ u, x = ((d+p-1)/p)*p + p*u := by
  have h₁ := Nat.mod_lt (d+p-1) hp
  have h₂ := Nat.div_add_mod (d+p-1) p
  rw [Nat.mul_comm p] at h₂
  have hb : (d+p-1)/p ≤ x/p := by
    apply (Nat.div_le_iff_le_mul hp).mpr
    have hw := Nat.div_add_mod x p
    rw [Nat.mul_comm p] at hw
    omega
  refine ⟨by omega,x/p - (d+p-1)/p,?_⟩
  rw [Nat.mul_sub,Nat.mul_comm _ p,Nat.add_sub_of_le (Nat.mul_le_mul_left _ hb)]
  have he := Nat.div_add_mod x p
  omega

theorem multiples_sound (hs : Sound test) (h : Node xs d m Y) {p : ℕ} (hp : 0 < p)
    (hy : ∀ x ∈ Y, x % p = 0) (ht : multiples test xs d m p = true) :
    0 ≤ balance (fixed xs ++ Y) := by
  let e := ((d+p-1)/p)*p
  have he : d ≤ e := by
    have h₁ := Nat.mod_lt (d+p-1) hp
    have h₂ := Nat.div_add_mod (d+p-1) p
    rw [Nat.mul_comm p] at h₂
    unfold e; omega
  have hy' : ∀ x ∈ Y, ∃ u, x = e + p*u :=
    fun x hx => (rounded d p x hp (h.low _ hx) (hy _ hx)).2
  have h' : Node xs e m Y := by
    refine ⟨h.gap.trans he,h.len,?_,h.wt,h.many,h.known⟩
    intro x hx
    obtain ⟨u,rfl⟩ := hy' x hx
    omega
  exact check_sound hs h' hp (by simp) hy' ht

theorem skip_sound (hs : Sound test) (h : Node xs d m Y) {p : ℕ} (hp : 0 < p)
    (ht : skip test xs d m p = true) : 0 ≤ balance (fixed xs ++ Y) := by
  simp only [skip,Bool.and_eq_true,List.all_eq_true] at ht
  by_cases hy : ∀ x ∈ Y, x % p = 0
  · exact multiples_sound hs h hp hy ht.1.2
  push_neg at hy
  obtain ⟨x,hx,hp⟩ := hy
  have he := List.perm_cons_erase hx
  rw [h.transferOne he]
  exact plain hs (h.takeOne he) (ht.2 x (h.mem_candidates hx hp))

end ZeroSearch
end NewSpider
