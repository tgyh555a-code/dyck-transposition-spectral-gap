import PairPotential
namespace DyckGraph
open Finset DyckStep
noncomputable section
open scoped Classical

variable {a : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- O denotes a marked slot, S one of the two remaining head slots, T a tail slot. -/
structure Cells (K : Type*) where
  ot : K
  st : K
  oo : K
  os : K
  ss : K

def pick (i : Point a) (o s t : K) := if i.val < a-2 then o else if i.val < a then s else t

def entry (M : Cells K) (i j : Point a) :=
  pick i (pick j M.oo M.os M.ot) (pick j M.os M.ss M.st) (pick j M.ot M.st 0)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem entry_comm (M : Cells K) (i j : Point a) : entry M i j = entry M j i := by
  unfold entry pick
  split_ifs <;> rfl

def tableFn (M : Cells K) (X : Vertex a 2) : K :=
  (∑ i ∈ X.1, ∑ j ∈ X.1.erase i, entry M i j) / 2

theorem table_pair (M : Cells K) (i j : Point a) (h : j ∈ partners i) :
    tableFn M (pair i j h) = entry M i j := by
  have hn := ((partners_mem i j).mp h).1
  simp [tableFn, pair, hn, hn.symm, entry_comm M j i]

omit [IsStrictOrderedRing K]
theorem pick_sum (ha : 2 ≤ a) (o s t : K) :
    (∑ i : Point a, pick i o s t) = ((a:K)-2)*o + 2*s + 2*t := by
  have e (i : Point a) : pick i o s t =
      (if i.val < a-2 then o-s else 0) + (if i.val < a then s-t else 0) + t := by
    unfold pick
    split_ifs <;> first | omega | ring
  simp only [e, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  change ((marked a).card:K)*(o-s) + ((head a).card:K)*(s-t) +
    (Fintype.card (Point a):K)*t = _
  rw [marked_card, head_card, Nat.cast_sub ha, Fintype.card_fin,
    show slotCount a 2 = a+2 by unfold slotCount; omega]
  push_cast
  ring

theorem head_sum (ha : 2 ≤ a) (o s t : K) :
    (∑ i ∈ head a, pick i o s t) = ((a:K)-2)*o + 2*s := by
  have e (i : Point a) : (if i.val < a then pick i o s t else 0) = pick i o s 0 := by
    unfold pick
    split_ifs <;> first | rfl | omega
  simp only [head, sum_filter, e, pick_sum ha, mul_zero, add_zero]

def Cells.rowO (M : Cells K) (a : K) := (a-3)*M.oo + 2*M.os + 2*M.ot
def Cells.rowS (M : Cells K) (a : K) := (a-2)*M.os + M.ss + 2*M.st
def Cells.rowT (M : Cells K) (a : K) := (a-2)*M.ot + 2*M.st

theorem row_formula (ha : 2 ≤ a) (f : Vertex a 2 → K) (M : Cells K)
    (hf : ∀ i j h, f (pair i j h) = entry M i j) (i : Point a) :
    rows f i = pick i (M.rowO a) (M.rowS a) (M.rowT a) := by
  have he : rows f i = ∑ j ∈ partners i, entry M i j := by
    rw [rows, fiber_sum]
    exact sum_congr rfl fun j hj => by rw [dif_pos hj, hf]
  rw [he, partners]
  split
  next hi =>
    rw [← add_left_inj (entry M i i), sum_erase_add _ _ (mem_univ _)]
    by_cases ho : i.val < a-2
    · have h (j : Point a) : entry M i j = pick j M.oo M.os M.ot := if_pos ho
      rw [show (∑ j, entry M i j) = _ from sum_congr rfl (fun j _ => h j), pick_sum ha]
      simp only [pick, entry, ho, if_true, Cells.rowO]
      ring
    · have h (j : Point a) : entry M i j = pick j M.os M.ss M.st := by
        unfold entry
        exact (if_neg ho).trans (if_pos hi)
      rw [show (∑ j, entry M i j) = _ from sum_congr rfl (fun j _ => h j), pick_sum ha]
      simp only [pick, entry, ho, if_false, hi, if_true, Cells.rowS]
      ring
  next hi =>
    have ho : ¬i.val < a-2 := by omega
    have h (j : Point a) : entry M i j = pick j M.ot M.st 0 := by
      unfold entry
      exact (if_neg ho).trans (if_neg hi)
    simp_rw [h]
    rw [head_sum ha]
    simp [pick, hi, ho, Cells.rowT]

def Cells.total (M : Cells K) (a : K) :=
  (a-2)*M.rowO a + 2*M.rowS a + 2*M.rowT a

theorem table_total (ha : 2 ≤ a) (f : Vertex a 2 → K) (M : Cells K)
    (hf : ∀ i j h, f (pair i j h) = entry M i j) :
    2 * ∑ X, f X = M.total a := by
  rw [← double_sum]
  change (∑ i, rows f i) = _
  simp_rw [row_formula ha f M hf]
  exact pick_sum ha _ _ _

#print axioms table_pair
#print axioms row_formula
#print axioms table_total
end
end DyckGraph
