import ConcreteGraph
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

namespace DyckGraph
open Finset
noncomputable section

instance vertexFintype (a r : ℕ) : Fintype (Vertex a r) :=
  @Fintype.ofFinite _ (finiteVertex a r)

variable {a r : ℕ} (ha : 2 ≤ a) (hr : 1 ≤ r)

def headSlot : Fin (slotCount a r) :=
  zeroSlot _ (by unfold slotCount; omega)

def absent (ha : 2 ≤ a) (hr : 1 ≤ r) (X : Vertex (a-1) r) : Vertex a r :=
  ⟨_, absentLayer_valid ha hr _ X.2⟩

def present (ha : 2 ≤ a) (hr : 1 ≤ r) (Y : Vertex (a+1) (r-1)) : Vertex a r :=
  ⟨_, presentLayer_valid ha hr _ Y.2⟩

theorem head_absent (X : Vertex (a-1) r) : headSlot ha hr ∉ (absent ha hr X).1 :=
  zero_not_mem_shiftUp _ _

theorem head_present (Y : Vertex (a+1) (r-1)) : headSlot ha hr ∈ (present ha hr Y).1 :=
  mem_insert_self _ _

theorem shiftUp_inj {n m : ℕ} (h : n+1 = m) (hn : 0 < n) :
    Function.Injective (shiftUp h) :=
  Function.LeftInverse.injective (shiftDown_shiftUp hn h)

theorem absent_inj : Function.Injective (absent ha hr) := by
  intro X Y e
  exact Subtype.ext (shiftUp_inj (absentSlotCount _ _ ha hr)
    (by unfold slotCount; omega) (congrArg Subtype.val e))

theorem present_inj : Function.Injective (present ha hr) := by
  intro X Y e
  have ee := congrArg (fun Z : Vertex a r => Z.val.erase (headSlot ha hr)) e
  change (insert (headSlot ha hr) (shiftUp (presentSlotCount _ _ ha hr) X.val)).erase _ =
    (insert (headSlot ha hr) (shiftUp (presentSlotCount _ _ ha hr) Y.val)).erase _ at ee
  erw [erase_insert (zero_not_mem_shiftUp _ _), erase_insert (zero_not_mem_shiftUp _ _)] at ee
  exact Subtype.ext (shiftUp_inj (presentSlotCount _ _ ha hr)
    (by unfold slotCount; omega) ee)

theorem absent_onto (Z : Vertex a r) (hz : headSlot ha hr ∉ Z.1) :
    ∃ X, absent ha hr X = Z := by
  have h := absentSlotCount _ _ ha hr
  have hn : 0 < slotCount (a-1) r := by unfold slotCount; omega
  let X := shiftDown hn h Z.1
  have e : shiftUp h X = Z.1 := (shiftUp_shiftDown hn h _).trans (erase_eq_of_not_mem hz)
  refine ⟨⟨X, ?_⟩, Subtype.ext e⟩
  constructor
  · rw [← shiftUp_card h, e, Z.2.1]
  intro j hj
  have hh := Z.2.2 j hj
  have cut : prefixCount a j = prefixCount (a-1) j + 1 := by unfold prefixCount; omega
  rw [← e, cut, shiftUp_filter, shiftUp_card] at hh
  exact hh

theorem present_onto (Z : Vertex a r) (hz : headSlot ha hr ∈ Z.1) :
    ∃ Y, present ha hr Y = Z := by
  have h := presentSlotCount _ _ ha hr
  have hn : 0 < slotCount (a+1) (r-1) := by unfold slotCount; omega
  let Y := shiftDown hn h Z.1
  have e : insert (headSlot ha hr) (shiftUp h Y) = Z.1 := by
    rw [show shiftUp h Y = Z.1.erase (headSlot ha hr) from shiftUp_shiftDown hn h _,
      insert_erase hz]
  refine ⟨⟨Y, ?_⟩, Subtype.ext e⟩
  constructor
  · have hs := Z.2.1
    erw [← e, card_insert_of_not_mem (zero_not_mem_shiftUp _ _), shiftUp_card] at hs
    omega
  intro j hj
  have hh := Z.2.2 (j+1) (by omega)
  have cut : prefixCount a (j+1) = prefixCount (a+1) j + 1 := by unfold prefixCount; omega
  have hz' : (headSlot ha hr).val < prefixCount (a+1) j + 1 := Nat.succ_pos _
  erw [← e, cut, filter_insert, if_pos hz', shiftUp_filter,
    card_insert_of_not_mem (zero_not_mem_shiftUp _ _), shiftUp_card] at hh
  exact Nat.le_of_succ_le_succ hh

def layerEquiv (ha : 2 ≤ a) (hr : 1 ≤ r) :
    Vertex (a-1) r ⊕ Vertex (a+1) (r-1) ≃ Vertex a r :=
  Equiv.ofBijective (Sum.elim (absent ha hr) (present ha hr)) (by
    constructor
    · rintro (X|X) (Y|Y) e
      · exact congrArg Sum.inl (absent_inj ha hr e)
      · change absent ha hr X = present ha hr Y at e
        exact (head_absent ha hr X (e.symm ▸ head_present ha hr Y)).elim
      · change present ha hr X = absent ha hr Y at e
        exact (head_absent ha hr Y (e ▸ head_present ha hr X)).elim
      · exact congrArg Sum.inr (present_inj ha hr e)
    · intro Z
      by_cases hz : headSlot ha hr ∈ Z.1
      · obtain ⟨Y, e⟩ := present_onto ha hr Z hz
        exact ⟨Sum.inr Y, e⟩
      · obtain ⟨X, e⟩ := absent_onto ha hr Z hz
        exact ⟨Sum.inl X, e⟩)

include ha hr in
theorem card_layers : Fintype.card (Vertex a r) =
    Fintype.card (Vertex (a-1) r) + Fintype.card (Vertex (a+1) (r-1)) := by
  rw [← Fintype.card_congr (layerEquiv ha hr), Fintype.card_sum]

include ha hr in
theorem sum_layers {K : Type*} [AddCommMonoid K] (f : Vertex a r → K) :
    ∑ Z, f Z = (∑ X, f (absent ha hr X)) + ∑ Y, f (present ha hr Y) := by
  rw [← Equiv.sum_comp (layerEquiv ha hr) f, Fintype.sum_sum_type]
  rfl

theorem shift_sdiff {n m : ℕ} (h : n+1 = m) (X Y : Finset (Fin n)) :
    (shiftUp h X \ shiftUp h Y).card = (X \ Y).card := by
  have hi : Function.Injective (fun i : Fin n => Fin.cast h i.succ) :=
    (Fin.cast_injective h).comp (Fin.succ_injective _)
  rw [← shiftUp_card h (X \ Y)]
  unfold shiftUp
  rw [image_sdiff _ _ hi]

theorem adj_absent (X Y : Vertex (a-1) r) :
    Adj (absent ha hr X) (absent ha hr Y) ↔ Adj X Y := by
  simp only [Adj, absent, shift_sdiff]

theorem adj_present (X Y : Vertex (a+1) (r-1)) :
    Adj (present ha hr X) (present ha hr Y) ↔ Adj X Y := by
  simp only [Adj, present, insert_sdiff_insert, sdiff_insert_of_not_mem
    (zero_not_mem_shiftUp _ _), shift_sdiff]

#print axioms layerEquiv
#print axioms card_layers
#print axioms adj_absent
#print axioms adj_present
end
end DyckGraph
