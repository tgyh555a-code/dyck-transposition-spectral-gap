import Layers
namespace DyckGraph
open Finset
noncomputable section
open scoped Classical
variable {a r n m : ℕ}

/-- Count allowed insertions after shortening the head block by two slots.
The resulting graph has the same ambient slots and rank increased by one. -/
def openings (X : Vertex a r) : Finset (Fin (slotCount a r)) :=
  univ.filter fun i => i ∉ X.1 ∧ ∀ j, j < r+1 →
    j+1 ≤ ((insert i X.1).filter fun k => k.val < prefixCount (a-2) j).card

def potential (X : Vertex a r) := (openings X).card

theorem mem_openings (X : Vertex a r) (i : Fin (slotCount a r)) :
    i ∈ openings X ↔ i ∉ X.1 ∧ ∀ j, j < r+1 →
    j+1 ≤ ((insert i X.1).filter fun k => k.val < prefixCount (a-2) j).card := by
  simp only [openings, mem_filter, mem_univ, true_and]

theorem potential_le (X : Vertex a r) : potential X ≤ slotCount a r - r := by
  have sub : openings X ⊆ univ \ X.1 := fun i hi =>
    mem_sdiff.mpr ⟨mem_univ _, ((mem_openings X i).mp hi).1⟩
  have hc := card_le_card sub
  rw [card_sdiff (subset_univ _), card_univ, Fintype.card_fin, X.2.1] at hc
  exact hc

theorem potential_two (X : Vertex 2 r) : potential X = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_not_mem.mpr
  intro i hi
  have h := ((mem_openings X i).mp hi).2 0 (Nat.succ_pos _)
  simp [prefixCount] at h

theorem potential_zero (X : Vertex a 0) : potential X = a - 2 := by
  have e : X.1 = ∅ := card_eq_zero.mp X.2.1
  have h : openings X = univ := by
    ext i
    rw [mem_openings, e]
    refine iff_of_true ⟨by simp, ?_⟩ (mem_univ _)
    intro j hj
    have hj0 : j = 0 := by omega
    subst j
    have hi : i.val < prefixCount (a-2) 0 := by
      exact i.isLt
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_insert_self _ _, hi⟩⟩
  simp [potential, h, slotCount]

def raiseSlot (h : n+1 = m) (i : Fin n) := Fin.cast h i.succ

theorem raise_mem (h : n+1 = m) (i : Fin n) (X : Finset (Fin n)) :
    raiseSlot h i ∈ shiftUp h X ↔ i ∈ X := by
  subst m
  change i.succ ∈ X.image Fin.succ ↔ _
  simp

theorem raise_ne (h : n+1 = m) (i : Fin n) :
    raiseSlot h i ≠ zeroSlot m (by omega) := by
  intro e
  have := congrArg Fin.val e
  simp [raiseSlot, zeroSlot] at this

theorem shift_insert (h : n+1 = m) (i : Fin n) (X : Finset (Fin n)) :
    shiftUp h (insert i X) = insert (raiseSlot h i) (shiftUp h X) := image_insert _ _ _

theorem filter_head (h : n+1 = m) (X : Finset (Fin n)) (q : ℕ) :
    ((insert (zeroSlot m (by omega)) (shiftUp h X)).filter fun i => i.val < q + 1).card =
      (X.filter fun i => i.val < q).card + 1 := by
  rw [filter_insert, if_pos (show (zeroSlot m (by omega)).val < q+1 from Nat.succ_pos _),
    shiftUp_filter, card_insert_of_not_mem (zero_not_mem_shiftUp _ _), shiftUp_card]

theorem slot_cases (h : n+1 = m) (i : Fin m) :
    i = zeroSlot m (by omega) ∨ ∃ j, i = raiseSlot h j := by
  subst m
  by_cases hi : i = 0
  · exact Or.inl hi
  exact Or.inr ⟨i.pred hi, (Fin.succ_pred i hi).symm⟩

variable (ha : 3 ≤ a) (hr : 1 ≤ r)
include ha
theorem potential_absent (X : Vertex (a-1) r) :
    potential (absent (by omega : 2 ≤ a) hr X) = potential X + 1 := by
  have ha2 : 2 ≤ a := by omega
  have h := absentSlotCount _ _ ha2 hr
  have e : openings (absent ha2 hr X) =
      insert (headSlot ha2 hr) (shiftUp h (openings X)) := by
    ext i
    rw [mem_openings, mem_insert]
    change (i ∉ shiftUp h X.1 ∧ _) ↔ _
    rcases slot_cases h i with rfl | ⟨k, rfl⟩
    · refine iff_of_true ⟨zero_not_mem_shiftUp _ _, ?_⟩ (Or.inl rfl)
      intro j hj
      change j+1 ≤ ((insert _ (shiftUp h X.1)).filter _).card
      cases j with
      | zero =>
        exact card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _,
          by simp [prefixCount, zeroSlot]; omega⟩⟩
      | succ j =>
        have hc : prefixCount (a-2) (j+1) = prefixCount (a-1) j + 1 := by
          unfold prefixCount; omega
        rw [hc, filter_head]
        exact Nat.succ_le_succ (X.2.2 j (by omega))
    · rw [raise_mem, show (raiseSlot h k = headSlot ha2 hr) = False from
        eq_false (raise_ne h k), false_or, raise_mem, mem_openings]
      apply and_congr_right
      intro _
      apply forall_congr'
      intro j
      have hc : prefixCount (a-2) j = prefixCount (a-1-2) j + 1 := by
        unfold prefixCount; omega
      change (j < _ → j+1 ≤ ((insert _ (shiftUp h X.1)).filter _).card) ↔ _
      rw [← shift_insert, hc, shiftUp_filter, shiftUp_card]
  unfold potential
  erw [e, card_insert_of_not_mem (zero_not_mem_shiftUp _ _), shiftUp_card]

theorem potential_present (Y : Vertex (a+1) (r-1)) :
    potential (present (by omega : 2 ≤ a) hr Y) = potential Y := by
  have ha2 : 2 ≤ a := by omega
  have h := presentSlotCount _ _ ha2 hr
  have e : openings (present ha2 hr Y) = shiftUp h (openings Y) := by
    ext i
    rw [mem_openings]
    rcases slot_cases h i with rfl | ⟨k, rfl⟩
    · exact iff_of_false (fun x => x.1 (head_present ha2 hr Y)) (zero_not_mem_shiftUp _ _)
    rw [raise_mem, mem_openings]
    have hn : raiseSlot h k ∉ (present ha2 hr Y).1 ↔ k ∉ Y.1 := by
      simp only [present, mem_insert, raise_ne, false_or, raise_mem]
    rw [hn]
    apply and_congr_right
    intro _
    change (∀ j, j < _ → j+1 ≤ ((insert _ (insert (zeroSlot _ _) (shiftUp h Y.1))).filter _).card) ↔ _
    rw [insert_comm, ← shift_insert]
    have hc (j : ℕ) : prefixCount (a-2) (j+1) = prefixCount (a+1-2) j + 1 := by
      unfold prefixCount; omega
    constructor
    · intro hp j hj
      have h1 := hp (j+1) (by omega)
      rw [hc, filter_head] at h1
      exact Nat.le_of_succ_le_succ h1
    · intro hp j hj
      cases j with
      | zero =>
        exact card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _,
          by simp [prefixCount, zeroSlot]; omega⟩⟩
      | succ j =>
        rw [hc, filter_head]
        exact Nat.succ_le_succ (hp j (by omega))
  unfold potential
  rw [e, shiftUp_card]

#print axioms potential_two
#print axioms potential_zero
#print axioms potential_absent
#print axioms potential_present
end
end DyckGraph
