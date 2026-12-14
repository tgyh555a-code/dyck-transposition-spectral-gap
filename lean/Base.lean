import Clone
namespace DyckGraph
open Finset DyckStep
noncomputable section
open scoped Classical
variable {a r : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def center (f : Vertex a r → K) (X : Vertex a r) := f X - avg f

theorem center_total (ha : 2 ≤ a) (f : Vertex a r → K) : ∑ X, center f X = 0 := by
  simp only [center, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, sum_avg ha f]
  exact sub_self _

theorem center_squares (ha : 2 ≤ a) (f : Vertex a r → K) :
    squares (center f) = size K a r * variance f := by
  have h : squares (center f) = squares f - 2 * (∑ X, f X) * avg f +
      size K a r * (avg f)^2 := by
    simp only [squares, center, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const,
      nsmul_eq_mul, card_univ, ← sum_mul, ← mul_sum, size]
  rw [h, squares_eq ha f, sum_avg ha f]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem center_raw (f : Vertex a r → K) : rawEnergy (center f) = rawEnergy f := by
  simp only [rawEnergy, edge, center, sub_sub_sub_cancel_right]

theorem from_center (ha : 2 ≤ a)
    (h : ∀ g : Vertex a r → K, (∑ X, g X) = 0 →
      ((a:K)+r-1)*squares g ≤ rawEnergy g) : Poincare K a r := by
  intro f
  have he := h (center f) (center_total ha f)
  rw [center_squares ha f, center_raw, raw_eq ha f, mul_left_comm] at he
  exact le_of_mul_le_mul_left he (size_pos ha K r)

theorem singleton_vertex (i : Fin (slotCount a 1)) : IsVertex a 1 {i} := by
  refine ⟨card_singleton _, fun j hj => ?_⟩
  have e : j = 0 := by omega
  subst j
  have hi : i.val < prefixCount a 0 := by
    have := i.isLt
    unfold slotCount at this
    unfold prefixCount
    omega
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_singleton_self _, hi⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem size_one : size K a 1 = (a:K) := by
  let e : Fin (slotCount a 1) ≃ Vertex a 1 := Equiv.ofBijective
    (fun i => ⟨{i}, singleton_vertex i⟩) (by
      constructor
      · intro i j he
        exact singleton_injective (congrArg Subtype.val he)
      · intro X
        obtain ⟨i,hi⟩ := card_eq_one.mp X.2.1
        exact ⟨i, Subtype.ext hi.symm⟩)
  simp [size, ← Fintype.card_congr e, slotCount]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem edge_one (f : Vertex a 1 → K) (X Z : Vertex a 1) :
    edge f X Z = (f X - f Z)^2 := by
  by_cases h : X = Z
  · subst Z; simp [edge]
  have hpos : 0 < (X.1 \ Z.1).card := by
    apply Nat.pos_of_ne_zero
    intro he
    have hs := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp he)
    exact h (Subtype.ext (eq_of_subset_of_card_le hs (by rw [X.2.1, Z.2.1])))
  have hle : (X.1 \ Z.1).card ≤ X.1.card := card_le_card sdiff_subset
  rw [X.2.1] at hle
  exact if_pos ((adj_iff_diff X Z).mpr (by omega))

theorem rank_one (ha : 2 ≤ a) : Poincare K a 1 := by
  apply from_center ha
  intro g hg
  have he : rawEnergy g = clique univ g := by simp [rawEnergy, edge_one, clique]
  have h : (Fintype.card (Vertex a 1):K) = a := size_one
  rw [he, starIdentity _ _ (by norm_num), hg, card_univ, h]
  simp [squares]

#print axioms center_squares
#print axioms rank_one
end
end DyckGraph
