import Split

namespace DyckGraph
open Finset DyckStep
noncomputable section
open scoped Classical



private theorem unit_slots (r : ℕ) : slotCount 2 r + 1 = slotCount 1 (r+1) := by
  unfold slotCount; omega

private def forced (r : ℕ) : Fin (slotCount 1 (r+1)) :=
  zeroSlot _ (by unfold slotCount; omega)

variable {r : ℕ}

def forceHead (X : Vertex 2 r) : Vertex 1 (r+1) := by
  refine ⟨insert (forced r) (shiftUp (unit_slots r) X.1), ?_⟩
  constructor
  · unfold forced
    rw [card_insert_of_not_mem (zero_not_mem_shiftUp _ _), shiftUp_card, X.2.1]
  intro j hj
  cases j with
  | zero =>
    exact card_pos.mpr ⟨_, mem_filter.mpr ⟨mem_insert_self _ _, Nat.zero_lt_succ 0⟩⟩
  | succ j =>
    have hc : prefixCount 1 (j+1) = prefixCount 2 j + 1 := by unfold prefixCount; omega
    unfold forced
    rw [hc, filter_head]
    exact Nat.succ_le_succ (X.2.2 j (by omega))

def forceEquiv (hr : 1 ≤ r) : Vertex 2 r ≃ Vertex 1 (r+1) :=
  Equiv.ofBijective forceHead (by
    have hn : 0 < slotCount 2 r := by unfold slotCount; omega
    constructor
    · intro X Z e
      have h := congrArg (fun V : Vertex 1 (r+1) => V.val.erase (forced r)) e
      simp only [forceHead, forced, erase_insert (zero_not_mem_shiftUp _ _)] at h
      exact Subtype.ext (shiftUp_inj _ hn h)
    intro Z
    have hz : forced r ∈ Z.1 := by
      obtain ⟨i, hi⟩ := card_pos.mp (Z.2.2 0 (by omega))
      obtain ⟨hi, h0⟩ := mem_filter.mp hi
      have he : i = forced r := by
        apply Fin.ext
        simp only [prefixCount] at h0
        simp [forced, zeroSlot]; omega
      exact he ▸ hi
    let X := shiftDown hn (unit_slots r) Z.1
    have e : insert (forced r) (shiftUp (unit_slots r) X) = Z.1 := by
      rw [show shiftUp (unit_slots r) X = Z.1.erase (forced r) from shiftUp_shiftDown hn _ _,
        insert_erase hz]
    refine ⟨⟨X, ?_⟩, Subtype.ext e⟩
    constructor
    · have hc := Z.2.1
      unfold forced at e
      rw [← e, card_insert_of_not_mem (zero_not_mem_shiftUp _ _), shiftUp_card] at hc
      omega
    intro j hj
    have hZ := Z.2.2 (j+1) (by omega)
    have hc : prefixCount 1 (j+1) = prefixCount 2 j + 1 := by unfold prefixCount; omega
    unfold forced at e
    rw [← e, hc, filter_head] at hZ
    exact Nat.le_of_succ_le_succ hZ)

theorem adj_force (X Z : Vertex 2 r) : Adj (forceHead X) (forceHead Z) ↔ Adj X Z := by
  simp only [Adj, forceHead, forced, insert_sdiff_insert,
    sdiff_insert_of_not_mem (zero_not_mem_shiftUp _ _), shift_sdiff]

private theorem sub_shift {n m k : ℕ} (u : n+1 = m) (v : k+1 = m)
    (S : Finset (Fin n)) (T : Finset (Fin k)) :
    shiftUp u S ⊆ shiftUp v T ↔ S.image Fin.val ⊆ T.image Fin.val := by
  have e : k = n := by omega
  subst k
  unfold shiftUp
  have hi : Function.Injective (fun i : Fin n => Fin.cast u i.succ) :=
    (Fin.cast_injective u).comp (Fin.succ_injective _)
  rw [image_subset_image_iff hi, image_subset_image_iff Fin.val_injective]

private theorem val_shift {n m : ℕ} (h : n+1 = m) (X : Finset (Fin n)) :
    (shiftUp h X).image Fin.val = (X.image Fin.val).image Nat.succ := by
  simp only [shiftUp, image_image]
  rfl

private theorem succ_subset (S T : Finset ℕ) :
    S.image Nat.succ ⊆ insert 0 (T.image Nat.succ) ↔ S ⊆ T := by
  rw [← image_subset_image_iff Nat.succ_injective (s := S) (t := T)]
  constructor
  · intro h i hi
    exact (mem_insert.mp (h hi)).resolve_left (by rintro rfl; simp at hi)
  · intro h; exact Subset.trans h (subset_insert _ _)

local notation "h₂" => (by decide : 2 ≤ (2:ℕ))
local notation "h₃" => (by decide : 2 ≤ (3:ℕ))
local notation "hs" => (Nat.succ_pos r)

variable (hr : 1 ≤ r)
theorem matched (X Z : Vertex 2 r) :
    forceHead X ∈ leaves h₂ hs (absent h₃ hr Z) ↔ Z = X := by
  rw [mem_leaves]
  unfold outer core
  simp only [absent, forceHead, forced, sub_shift, image_insert, val_shift]
  erw [succ_subset, image_subset_image_iff Fin.val_injective]
  exact ⟨fun h => Subtype.ext (eq_of_subset_of_card_le h (by rw [X.2.1, Z.2.1])),
    fun e => e ▸ Subset.rfl⟩

theorem cloned (X : Vertex 2 r) (Y : Vertex 4 (r-1)) :
    forceHead X ∈ leaves h₂ hs (present h₃ hr Y) ↔ X ∈ leaves h₃ hr Y := by
  rw [mem_leaves, mem_leaves]
  unfold outer core
  simp only [absent, present, forceHead, forced, sub_shift, image_insert, val_shift]
  simp only [zeroSlot]
  simp only [insert_subset_iff, mem_insert_self, true_and]
  exact succ_subset _ _

#print axioms forceEquiv
#print axioms adj_force
#print axioms matched
#print axioms cloned
end
end DyckGraph
