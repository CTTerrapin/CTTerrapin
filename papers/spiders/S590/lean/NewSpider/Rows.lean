import NewSpider.DP
import NewSpider.Compression
import NewSpiderExec.Rows

/-!
# Sparse row updates

For each selected profile, the only possible nonzero contributions
occur at the target weights. Updating the row at these indices is
sufficient, even if the targets are not sorted.
-/
namespace NewSpider.Scores
open DP

@[simp] theorem deposit_size (base step x w : ℕ) (a : Row) :
    (deposit base step x a w).size = a.size := by
  unfold deposit
  split <;> simp

private theorem dep_mono (base step x w t : ℕ) (a : Row) :
    get a t ≤ get (deposit base step x a w) t := by
  unfold deposit
  split
  · simp only [DP.get,Array.getElem?_modify]
    split
    · cases a[t]? <;> simp
    · exact le_rfl
  · exact le_rfl

private theorem dep_hit {base step x w t : ℕ} {a : Row} (hs : 0 < step)
    (hw : base + step*t = w) (ht : t < a.size) :
    get (deposit base step x a w) t = get a t + x := by
  subst w
  simp [DP.get,deposit,Nat.mul_mod_right, Nat.mul_div_cancel_left _ hs,
    Array.getElem?_modify,Array.getElem?_eq_getElem ht]

@[simp] theorem fold_size (base step x : ℕ) (ts : List ℕ) (a : Row) :
    (ts.foldl (deposit base step x) a).size = a.size := by
  induction ts generalizing a with
  | nil => rfl
  | cons w ts ih => rw [List.foldl_cons,ih,deposit_size]

private theorem fold_mono (base step x t : ℕ) (ts : List ℕ) (a : Row) :
    get a t ≤ get (ts.foldl (deposit base step x) a) t := by
  induction ts generalizing a with
  | nil => exact le_rfl
  | cons w ts ih => exact (dep_mono _ _ _ w _ _).trans (ih _)

private theorem fold_hit {base step x t : ℕ} {ts : List ℕ} {a : Row} (hs : 0 < step)
    (hw : base + step*t ∈ ts) (ht : t < a.size) :
    get a t + x ≤ get (ts.foldl (deposit base step x) a) t := by
  induction ts generalizing a with
  | nil => simp at hw
  | cons w ts ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hw with he|he
    · exact le_trans (dep_hit hs he ht).ge (fold_mono _ _ _ _ _ _)
    · exact le_trans (Nat.add_le_add_right (dep_mono _ _ _ _ _ _) _)
        (ih he (by rw [deposit_size];exact ht))

@[simp] theorem push_size (p : Params) (h m : ℕ) (a : Row) (q : Pick) :
    (push p h m a q).size = a.size := by
  simp only [push]
  split <;> simp

def credit (p : Params) (h m t : ℕ) (q : Pick) : ℚ :=
  if q.w + h*p.d + p.step*t ∈ targets p.single then (amount p h m q : ℚ) else 0

theorem target_bounds {s : ℕ} {b : Bool} (h : s ∈ targets b) :
    577 ≤ s ∧ s ≤ 593 := by
  cases b <;> simp [targets] at h <;> omega

theorem push_le {p : Params} (hs : 0 < p.step) {t : ℕ} (ht : t ≤ p.E)
    (h m : ℕ) (a : Row) (ha : a.size = p.E+1) (q : Pick) :
    (get a t : ℚ) + credit p h m t q ≤ (get (push p h m a q) t : ℚ) := by
  by_cases he : q.w + h*p.d + p.step*t ∈ targets p.single
  · have := target_bounds he
    have := Nat.mul_le_mul_left p.step ht
    have h0 : (decide (q.w+h*p.d > 593) || decide (q.w+h*p.d+p.step*p.E < 577)) = false := by
      simp; omega
    rw [credit,if_pos he,push,if_neg (by exact Bool.not_eq_true _ |>.mpr h0)]
    exact_mod_cast fold_hit (x := amount p h m q) hs he (by omega : t < a.size)
  · rw [credit,if_neg he,add_zero,push]
    split
    · exact le_rfl
    · exact_mod_cast fold_mono _ _ _ _ _ _

@[simp] theorem push_all_size (p : Params) (h m : ℕ) (a : Row) (qs : List Pick) :
    (qs.foldl (push p h m) a).size = a.size := by
  induction qs generalizing a with
  | nil => rfl
  | cons q qs ih => rw [List.foldl_cons,ih,push_size]

theorem push_all_le {p : Params} (hs : 0 < p.step) {t : ℕ} (ht : t ≤ p.E)
    (h m : ℕ) (qs : List Pick) (a : Row) (ha : a.size = p.E+1) :
    (get a t : ℚ) + (qs.map (credit p h m t)).sum ≤
      (get (qs.foldl (push p h m) a) t : ℚ) := by
  induction qs generalizing a with
  | nil => simp
  | cons q qs ih =>
    rw [List.foldl_cons,List.map_cons,List.sum_cons,← add_assoc]
    exact le_trans (add_le_add_right (push_le hs ht h m a ha q) _)
      (ih _ (by rw [push_size,ha]))

@[simp] theorem add_size (p : Params) (qs : List Pick) (h : ℕ) (a : Row) :
    (addRow p qs h a).size = a.size := by
  unfold addRow
  split <;> simp

theorem width_eq (xs : Blocks) : width xs = (fixed xs).length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [width,fixed,List.flatMap_cons,List.map_cons,List.sum_cons,List.length_append,
      List.length_replicate] at *
    omega

theorem weight_eq (xs : Blocks) : weight xs = (fixed xs).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [weight,fixed,List.flatMap_cons,List.map_cons,List.sum_cons,List.sum_append,
      List.sum_replicate,nsmul_eq_mul,Nat.cast_id] at *
    omega

theorem upper_eq (xs : Blocks) : upper xs = ((fixed xs).map high).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [upper,fixed,List.flatMap_cons,List.map_cons,List.sum_cons,List.sum_append,
      List.map_append,List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_id] at *
    omega

end NewSpider.Scores
