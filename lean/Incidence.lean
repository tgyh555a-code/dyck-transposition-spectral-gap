import Potential

namespace DyckGraph
open Finset
noncomputable section
open scoped Classical
variable {a r : ℕ} (ha : 2 ≤ a) (hr : 1 ≤ r)

def outer := fun X : Vertex (a-1) r => (absent ha hr X).1
def core := fun Y : Vertex (a+1) (r-1) => shiftUp (presentSlotCount _ _ ha hr) Y.1

theorem outer_inj : Function.Injective (outer ha hr) :=
  fun _ _ e => absent_inj ha hr (Subtype.ext e)

theorem core_inj : Function.Injective (core ha hr) :=
  fun _ _ e => present_inj ha hr (Subtype.ext (congrArg (insert (headSlot ha hr)) e))

theorem outer_card (X : Vertex (a-1) r) : (outer ha hr X).card = r :=
  (absent ha hr X).2.1

theorem core_card (Y : Vertex (a+1) (r-1)) : (core ha hr Y).card = r-1 := by
  rw [core, shiftUp_card, Y.2.1]

theorem adj_iff_diff {b k : ℕ} (X Y : Vertex b k) :
    Adj X Y ↔ (X.1 \ Y.1).card = 1 := by
  have h := card_sdiff_comm (X.2.1.trans Y.2.1.symm)
  exact ⟨And.left, fun e => ⟨e, h.symm.trans e⟩⟩

theorem cross_iff (X : Vertex (a-1) r) (Y : Vertex (a+1) (r-1)) :
    Adj (absent ha hr X) (present ha hr Y) ↔ core ha hr Y ⊆ outer ha hr X := by
  rw [adj_iff_diff]
  change (outer ha hr X \ insert (headSlot ha hr) (core ha hr Y)).card = 1 ↔ _
  have hn : headSlot ha hr ∉ outer ha hr X := head_absent ha hr X
  rw [sdiff_insert_of_not_mem hn]
  constructor
  · intro e
    have h := card_sdiff_add_card_inter (outer ha hr X) (core ha hr Y)
    rw [e, outer_card] at h
    have he : outer ha hr X ∩ core ha hr Y = core ha hr Y :=
      eq_of_subset_of_card_le inter_subset_right (by rw [core_card]; omega)
    exact fun i hi => (mem_inter.mp (he.symm ▸ hi : i ∈ outer ha hr X ∩ core ha hr Y)).1
  · intro h
    rw [card_sdiff h, outer_card, core_card]
    omega

theorem exists_core (X : Vertex (a-1) r) (S : Finset (Fin (slotCount a r)))
    (hs : S ⊆ outer ha hr X) (hc : S.card = r-1) :
    ∃ Y, core ha hr Y = S := by
  have hz : headSlot ha hr ∉ S := fun h => head_absent ha hr X (hs h)
  have hv : IsVertex a r (insert (headSlot ha hr) S) := by
    constructor
    · rw [card_insert_of_not_mem hz, hc]; omega
    intro j hj
    let P := fun i : Fin (slotCount a r) => i.val < prefixCount a j
    have hp : P (headSlot ha hr) := by simp [P, headSlot, zeroSlot, prefixCount]; omega
    have hn : headSlot ha hr ∉ S.filter P := fun h => hz (mem_filter.mp h).1
    change j+1 ≤ ((insert (headSlot ha hr) S).filter P).card
    rw [filter_insert, if_pos hp, card_insert_of_not_mem hn]
    have hh : j+1 ≤ ((outer ha hr X).filter P).card := (absent ha hr X).2.2 j hj
    have hd : (outer ha hr X).filter P \ S.filter P ⊆ outer ha hr X \ S := by
      intro i hi
      obtain ⟨hi, hi'⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨(mem_filter.mp hi).1, fun h =>
        hi' (mem_filter.mpr ⟨h, (mem_filter.mp hi).2⟩)⟩
    have hle := card_le_card hd
    rw [card_sdiff hs, outer_card, hc] at hle
    have hh' : ((outer ha hr X).filter P).card ≤
        ((outer ha hr X).filter P \ S.filter P).card + (S.filter P).card :=
      card_le_card_sdiff_add_card
    omega
  obtain ⟨Y, he⟩ := present_onto ha hr ⟨_, hv⟩ (mem_insert_self _ _)
  have e : insert (headSlot ha hr) (core ha hr Y) = insert (headSlot ha hr) S :=
    congrArg Subtype.val he
  have hy : headSlot ha hr ∉ core ha hr Y := zero_not_mem_shiftUp _ _
  have he' := congrArg (fun T : Finset _ => T.erase (headSlot ha hr)) e
  dsimp only at he'
  rw [erase_insert hy, erase_insert hz] at he'
  exact ⟨Y, he'⟩

def leaves (Y : Vertex (a+1) (r-1)) :=
  univ.filter fun X : Vertex (a-1) r => core ha hr Y ⊆ outer ha hr X

def centers (X : Vertex (a-1) r) :=
  univ.filter fun Y : Vertex (a+1) (r-1) => core ha hr Y ⊆ outer ha hr X

theorem mem_leaves (X : Vertex (a-1) r) (Y : Vertex (a+1) (r-1)) :
    X ∈ leaves ha hr Y ↔ core ha hr Y ⊆ outer ha hr X := by simp [leaves]

theorem mem_centers (X : Vertex (a-1) r) (Y : Vertex (a+1) (r-1)) :
    Y ∈ centers ha hr X ↔ core ha hr Y ⊆ outer ha hr X := by simp [centers]

theorem one_extra {α : Type*} [DecidableEq α] {S T : Finset α} (hs : S ⊆ T)
    (hc : T.card = S.card + 1) :
    ∃ i ∈ T, i ∉ S ∧ T = insert i S ∧ S = T.erase i := by
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (T \ S).card by rw [card_sdiff hs, hc]; omega)
  obtain ⟨hit, his⟩ := mem_sdiff.mp hi
  have e : insert i S = T := eq_of_subset_of_card_le (insert_subset hit hs)
    (by rw [card_insert_of_not_mem his, hc])
  exact ⟨i, hit, his, e.symm, by rw [← e, erase_insert his]⟩

theorem centers_card (X : Vertex (a-1) r) : (centers ha hr X).card = r := by
  have ex (i) (hi : i ∈ outer ha hr X) : ∃ Y, core ha hr Y = (outer ha hr X).erase i :=
    exists_core ha hr X _ (erase_subset _ _) (by rw [card_erase_of_mem hi, outer_card])
  choose f hf using ex
  refine Eq.trans ?_ (outer_card ha hr X)
  symm
  apply card_bij f
  · intro i hi
    rw [mem_centers, hf]
    exact erase_subset _ _
  · intro i hi j hj e
    have he := (hf i hi).symm.trans ((congrArg (core ha hr) e).trans (hf j hj))
    by_contra hne
    have hm := mem_erase.mpr ⟨hne, hi⟩
    rw [← he] at hm
    exact not_mem_erase _ _ hm
  · intro Y hY
    obtain ⟨i, hi, _, _, he⟩ := one_extra ((mem_centers ha hr X Y).mp hY)
      (by rw [outer_card, core_card]; omega)
    exact ⟨i, hi, core_inj ha hr ((hf i hi).trans he.symm)⟩

theorem openings_iff (Y : Vertex (a+1) (r-1)) (i : Fin (slotCount (a+1) (r-1))) :
    i ∈ openings Y ↔ ∃ X, outer ha hr X =
      insert (raiseSlot (presentSlotCount _ _ ha hr) i) (core ha hr Y) := by
  have h := presentSlotCount _ _ ha hr
  have hcut (j : ℕ) : prefixCount a j = prefixCount (a+1-2) j + 1 := by
    unfold prefixCount; omega
  rw [mem_openings]
  change _ ↔ ∃ X, outer ha hr X = insert (raiseSlot h i) (shiftUp h Y.1)
  rw [← shift_insert]
  constructor
  · rintro ⟨hn, hp⟩
    have hv : IsVertex a r (shiftUp h (insert i Y.1)) := by
      constructor
      · rw [shiftUp_card, card_insert_of_not_mem hn, Y.2.1]; omega
      intro j hj
      rw [hcut, shiftUp_filter, shiftUp_card]
      exact hp j (by omega)
    obtain ⟨X, he⟩ := absent_onto ha hr ⟨_, hv⟩ (zero_not_mem_shiftUp _ _)
    exact ⟨X, congrArg Subtype.val he⟩
  · rintro ⟨X, e⟩
    have hv : IsVertex a r (outer ha hr X) := (absent ha hr X).2
    rw [e] at hv
    constructor
    · intro hi
      have hh := hv.1
      rw [shiftUp_card, insert_eq_of_mem hi, Y.2.1] at hh
      omega
    intro j hj
    have hh := hv.2 j (by omega)
    rw [hcut, shiftUp_filter, shiftUp_card] at hh
    exact hh

theorem leaves_card (Y : Vertex (a+1) (r-1)) :
    (leaves ha hr Y).card = potential Y := by
  have h := presentSlotCount _ _ ha hr
  choose f hf using fun i hi => (openings_iff ha hr Y i).mp hi
  symm
  apply card_bij f
  · intro i hi
    rw [mem_leaves, hf]
    exact subset_insert _ _
  · intro i hi j hj e
    have he := (hf i hi).symm.trans ((congrArg (outer ha hr) e).trans (hf j hj))
    have hm : raiseSlot h i ∈ insert (raiseSlot h j) (core ha hr Y) := he ▸ mem_insert_self _ _
    rcases mem_insert.mp hm with ht | ht
    · exact Fin.succ_injective _ (Fin.cast_injective h ht)
    exact (((mem_openings Y i).mp hi).1 ((raise_mem h i Y.1).mp ht)).elim
  · intro X hX
    obtain ⟨i, hi, _, he, _⟩ := one_extra ((mem_leaves ha hr X Y).mp hX)
      (by rw [outer_card, core_card]; omega)
    rcases slot_cases h i with rfl | ⟨k, rfl⟩
    · exact (head_absent ha hr X hi).elim
    have hk := (openings_iff ha hr Y k).mpr ⟨X, he⟩
    exact ⟨k, hk, outer_inj ha hr ((hf k hk).trans he.symm)⟩

#print axioms leaves_card
#print axioms cross_iff
#print axioms exists_core
#print axioms centers_card
end
end DyckGraph
