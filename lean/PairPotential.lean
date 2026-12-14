import RankTwo
namespace DyckGraph
open Finset DyckStep
noncomputable section
open scoped Classical
variable {a : ℕ}

def marked (a : ℕ) := univ.filter fun i : Point a => i.val < a-2

theorem marked_card (a : ℕ) : (marked a).card = a-2 := by
  let f (i : Fin (a-2)) : Point a := ⟨i.val, by unfold slotCount; omega⟩
  have e : marked a = univ.image f := by
    ext i
    simp only [marked, mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun hi => ⟨⟨_, hi⟩, rfl⟩, by rintro ⟨j, rfl⟩; exact j.isLt⟩
  have hinj : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun i : Point a => i.val) h)
  rw [e, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

theorem opening_pair (ha : 2 ≤ a) (i j : Point a) (hi : i.val < a)
    (h : j ∈ partners i) (x : Point a) :
    x ∈ openings (pair i j h) ↔
      x ∉ ({i,j} : Finset _) ∧ (x.val < a-2 ∨ i.val < a-2 ∨ j.val < a-2) ∧
      (x.val < a ∨ j.val < a) := by
  have hn := ((partners_mem i j).mp h).1
  rw [mem_openings]
  apply and_congr_right
  intro hx
  have hxi : x ≠ i := fun e => hx (e ▸ mem_insert_self _ _)
  have hxj : x ≠ j := fun e => hx (by rw [e]; simp [pair])
  let U : Finset (Point a) := {x,i,j}
  have e0 : 1 ≤ (U.filter (fun k => k.val < prefixCount (a-2) 0)).card ↔
      x.val < a-2 ∨ i.val < a-2 ∨ j.val < a-2 := by
    rw [show prefixCount (a-2) 0 = a-2 by simp [prefixCount]]
    simp only [U, filter_insert, filter_singleton]
    by_cases h1 : x.val < a-2 <;> by_cases h2 : i.val < a-2 <;> by_cases h3 : j.val < a-2 <;>
      simp [h1,h2,h3]
  have e1 : 2 ≤ (U.filter (fun k => k.val < prefixCount (a-2) 1)).card ↔
      x.val < a ∨ j.val < a := by
    rw [show prefixCount (a-2) 1 = a by unfold prefixCount; omega]
    simp only [U, filter_insert, filter_singleton, if_pos hi]
    by_cases h1 : x.val < a <;> by_cases h2 : j.val < a <;>
      simp [h1,h2,hn,hxi,hxj]
  have e2 : 3 ≤ (U.filter (fun k => k.val < prefixCount (a-2) 2)).card := by
    have hh (k : Point a) : k.val < prefixCount (a-2) 2 := by
      have := k.isLt
      unfold slotCount at this
      unfold prefixCount; omega
    rw [filter_true_of_mem (fun i _ => hh i)]
    simp [U, hn, hxi, hxj]
  constructor
  · intro hc; exact ⟨e0.mp (hc 0 (by decide)), e1.mp (hc 1 (by decide))⟩
  · rintro ⟨h0,h1⟩ k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact e0.mpr h0
    · exact e1.mpr h1
    · exact e2

theorem potential_pair (ha : 2 ≤ a) (i j : Point a) (hi : i.val < a) (h : j ∈ partners i) :
    potential (pair i j h) =
      if i.val < a-2 ∨ j.val < a-2 then (if j.val < a then a else a-1) else a-2 := by
  unfold potential
  split
  next hm =>
    split
    next hj =>
      have e : openings (pair i j h) = univ \ (pair i j h).1 := by
        ext x
        rw [opening_pair ha i j hi h]
        simp [hm, hj, pair]
      rw [e, card_sdiff (subset_univ _), card_univ, Fintype.card_fin, (pair i j h).2.1]
      unfold slotCount; omega
    next hj =>
      have e : openings (pair i j h) = (head a).erase i := by
        ext x
        rw [opening_pair ha i j hi h]
        simp only [mem_insert, mem_singleton, hm, or_true, hj, or_false, true_and,
          mem_erase, head, mem_filter, mem_univ]
        exact ⟨fun hh => ⟨fun he => hh.1 (Or.inl he), hh.2⟩,
          fun hh => ⟨fun h' => h'.elim hh.1 (fun e => hj (e ▸ hh.2)), hh.2⟩⟩
      rw [e, card_erase_of_mem (by simp [head, hi]), head_card]
  next hm =>
    have e : openings (pair i j h) = marked a := by
      ext x
      rw [opening_pair ha i j hi h]
      simp only [mem_insert, mem_singleton, hm, or_false, marked, mem_filter, mem_univ, true_and]
      constructor
      · exact fun hh => hh.2.1
      · intro hx
        refine ⟨?_,hx,Or.inl (by omega)⟩
        rintro (rfl|rfl) <;> omega
    rw [e, marked_card]

#print axioms potential_pair
end
end DyckGraph
