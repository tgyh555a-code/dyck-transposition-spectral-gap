import Incidence
import Induction
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace DyckGraph
open Finset
noncomputable section
open scoped Classical

variable {a r : ℕ} (ha : 2 ≤ a) (hr : 1 ≤ r)

theorem common_card (X Z : Vertex (a-1) r) (hne : X ≠ Z) :
    (centers ha hr X ∩ centers ha hr Z).card = if Adj X Z then 1 else 0 := by
  let I := outer ha hr X ∩ outer ha hr Z
  have hlt : I.card < r := by
    apply lt_of_not_ge
    intro h
    have hX : I = outer ha hr X := eq_of_subset_of_card_le inter_subset_left
      (by rw [outer_card]; exact h)
    have hZ : I = outer ha hr Z := eq_of_subset_of_card_le inter_subset_right
      (by rw [outer_card]; exact h)
    exact hne (outer_inj ha hr (hX.symm.trans hZ))
  have hadj : Adj X Z ↔ I.card = r-1 := by
    rw [← adj_absent ha hr, adj_iff_diff]
    change (outer ha hr X \ outer ha hr Z).card = 1 ↔ _
    have e : (outer ha hr X \ outer ha hr Z).card + I.card = r :=
      (card_sdiff_add_card_inter _ _).trans (outer_card ha hr X)
    omega
  have hmem (Y) : Y ∈ centers ha hr X ∩ centers ha hr Z ↔ core ha hr Y = I := by
    rw [mem_inter, mem_centers, mem_centers]
    constructor
    · rintro ⟨hx, hz⟩
      exact eq_of_subset_of_card_le (subset_inter hx hz) (by rw [core_card]; omega)
    · intro h
      rw [h]
      exact ⟨inter_subset_left, inter_subset_right⟩
  split
  next he =>
    obtain ⟨Y, hY⟩ := exists_core ha hr X I inter_subset_left (hadj.mp he)
    apply card_eq_one.mpr
    refine ⟨Y, ?_⟩
    ext W
    rw [hmem, mem_singleton, ← hY, (core_inj ha hr).eq_iff]
  next he =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_not_mem.mpr
    intro Y hY
    exact he (hadj.mpr (by rw [← (hmem Y).mp hY, core_card]))

variable {K : Type*} [Field K]

theorem sum_cross (f : Vertex (a-1) r → Vertex (a+1) (r-1) → K) :
    (∑ Y, ∑ X ∈ leaves ha hr Y, f X Y) =
    ∑ X, ∑ Y ∈ centers ha hr X, f X Y := by
  simp only [leaves, centers, sum_filter]
  rw [sum_comm]

theorem sum_left (f : Vertex (a-1) r → K) :
    (∑ Y, ∑ X ∈ leaves ha hr Y, f X) = (r:K) * ∑ X, f X := by
  rw [sum_cross ha hr (fun X _ => f X)]
  simp [sum_const, centers_card, nsmul_eq_mul, mul_sum]

theorem sum_right (f : Vertex (a+1) (r-1) → K) :
    (∑ Y, ∑ _X ∈ leaves ha hr Y, f Y) = ∑ Y, (potential Y:K) * f Y := by
  simp [sum_const, leaves_card, nsmul_eq_mul]

variable (K)
def size (a r : ℕ) : K := Fintype.card (Vertex a r)

include ha hr in
theorem balance :
    (∑ Y : Vertex (a+1) (r-1), (potential Y:K)) = r * size K (a-1) r := by
  have h := sum_left ha hr (fun _ => (1:K))
  simpa [size, leaves_card, nsmul_eq_mul] using h

include ha hr in
theorem size_layers : size K a r = size K (a-1) r + size K (a+1) (r-1) := by
  simp [size, card_layers ha hr]

include ha in
theorem size_pos [LinearOrder K] [IsStrictOrderedRing K] (r : ℕ) : 0 < size K a r := by
  haveI := nonemptyVertex a r ha
  unfold size
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Vertex a r))

#print axioms common_card
#print axioms sum_cross
#print axioms balance
end
end DyckGraph
