import Base

namespace DyckGraph
open Finset DyckStep
noncomputable section
open scoped Classical

variable {a : ℕ} {K : Type*} [Field K]
abbrev Point (a : ℕ) := Fin (slotCount a 2)

def head (a : ℕ) := univ.filter fun i : Point a => i.val < a

theorem head_card (a : ℕ) : (head a).card = a := by
  let f (i : Fin a) : Point a := ⟨i.val, by unfold slotCount; omega⟩
  have e : head a = univ.image f := by
    ext i
    simp only [head, mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun hi => ⟨⟨_, hi⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.isLt⟩
  have hinj : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun i : Point a => i.val) h)
  rw [e, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

def fiber (i : Point a) := univ.filter fun X : Vertex a 2 => i ∈ X.1

def partners (i : Point a) := if i.val < a then univ.erase i else head a

theorem partners_mem (i j : Point a) :
    j ∈ partners i ↔ i ≠ j ∧ (i.val < a ∨ j.val < a) := by
  unfold partners
  split
  next hi => simp [hi, ne_comm]
  next hi =>
    simp only [head, mem_filter, mem_univ, true_and, hi, false_or]
    exact ⟨fun hj => ⟨by rintro rfl; contradiction, hj⟩, And.right⟩

theorem pair_valid (i j : Point a) (h : j ∈ partners i) : IsVertex a 2 {i, j} := by
  obtain ⟨hne, hor⟩ := (partners_mem i j).mp h
  have hc : ({i,j} : Finset _).card = 2 := by simp [hne]
  refine ⟨hc, fun k hk => ?_⟩
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl|rfl
  · apply card_pos.mpr
    rcases hor with hi|hj
    · exact ⟨i, mem_filter.mpr ⟨by simp, hi⟩⟩
    · exact ⟨j, mem_filter.mpr ⟨by simp, hj⟩⟩
  · have hcut (x : Point a) : x.val < prefixCount a 1 := by
      have := x.isLt
      unfold slotCount at this
      unfold prefixCount
      omega
    rw [filter_true_of_mem (fun x _ => hcut x), hc]

def pair (i j : Point a) (h : j ∈ partners i) : Vertex a 2 := ⟨{i,j}, pair_valid i j h⟩

theorem pair_cases (X : Vertex a 2) :
    ∃ i j : Point a, i.val < a ∧ ∃ h : j ∈ partners i, X = pair i j h := by
  obtain ⟨i, hi⟩ := card_pos.mp (X.2.2 0 (by decide))
  obtain ⟨hi, h⟩ := mem_filter.mp hi
  obtain ⟨j, hj⟩ := card_eq_one.mp (show (X.1.erase i).card = 1 by
    rw [card_erase_of_mem hi, X.2.1])
  have hn : i ≠ j := by
    intro he
    exact not_mem_erase i X.1 (by rw [hj, he]; simp)
  exact ⟨i, j, h, (partners_mem i j).mpr ⟨hn, Or.inl h⟩, Subtype.ext
    ((insert_erase hi).symm.trans (congrArg (insert i) hj))⟩

theorem fiber_sum (i : Point a) (f : Vertex a 2 → K) :
    ∑ X ∈ fiber i, f X = ∑ j ∈ partners i, if h : j ∈ partners i then f (pair i j h) else 0 := by
  symm
  apply sum_bij (fun j hj => pair i j hj)
  · intro j hj; simp [fiber, pair]
  · intro j hj k hk e
    have h : ({i,j} : Finset _) = {i,k} := congrArg Subtype.val e
    have hm : j ∈ ({i,k} : Finset _) := by rw [← h]; simp
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left ((partners_mem i j).mp hj).1.symm)
  · intro X hX
    have hi : i ∈ X.1 := (mem_filter.mp hX).2
    obtain ⟨j, hj⟩ := card_eq_one.mp (show (X.1.erase i).card = 1 by
      rw [card_erase_of_mem hi, X.2.1])
    have e : X.1 = {i,j} := (insert_erase hi).symm.trans (congrArg (insert i) hj)
    have hn : i ≠ j := by
      intro he
      exact not_mem_erase i X.1 (by rw [hj, he]; simp)
    obtain ⟨x,hx⟩ := card_pos.mp (X.2.2 0 (by decide))
    obtain ⟨hx,hlt⟩ := mem_filter.mp hx
    rw [e, mem_insert, mem_singleton] at hx
    have hs : i.val < a ∨ j.val < a := by
      rcases hx with rfl|rfl
      · exact Or.inl hlt
      · exact Or.inr hlt
    exact ⟨j, (partners_mem i j).mpr ⟨hn, hs⟩, Subtype.ext e.symm⟩
  · intro j hj; simp [hj]

theorem fiber_card (i : Point a) :
    (fiber i).card = if i.val < a then a+1 else a := by
  have e := fiber_sum (K:=ℚ) i (fun _ => 1)
  have hh : (fiber i).card = (partners i).card := by
    have e' : (∑ _X ∈ fiber i, (1:ℚ)) = (∑ _j ∈ partners i, (1:ℚ)) :=
      e.trans (sum_congr rfl fun j hj => by rw [dif_pos hj])
    simpa using e'
  rw [hh, partners]
  split
  · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    unfold slotCount; omega
  · exact head_card a

theorem sum_fiber (f : Point a → Vertex a 2 → K) :
    (∑ i, ∑ X ∈ fiber i, f i X) = ∑ X, ∑ i ∈ X.1, f i X := by
  simp only [fiber, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun X _ => ?_
  rw [← sum_filter]
  congr 1
  ext i; simp

theorem double_sum (f : Vertex a 2 → K) :
    (∑ i : Point a, ∑ X ∈ fiber i, f X) = 2 * ∑ X, f X := by
  rw [sum_fiber (fun _ X => f X)]
  simp [sum_const, nsmul_eq_mul, mul_sum, fun X : Vertex a 2 => X.2.1]

#print axioms pair_cases
#print axioms fiber_sum
#print axioms fiber_card
#print axioms double_sum
end
end DyckGraph
