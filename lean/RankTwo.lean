import Pairs
namespace DyckGraph
open Finset DyckStep
noncomputable section
open scoped Classical
variable {a : ℕ} {K : Type*} [Field K]

def rows (f : Vertex a 2 → K) (i : Point a) := ∑ X ∈ fiber i, f X
def liftRow (s : Point a → K) (X : Vertex a 2) := ∑ i ∈ X.1, s i

theorem row_pairing (s : Point a → K) (f : Vertex a 2 → K) :
    ∑ X, liftRow s X * f X = ∑ i, s i * rows f i := by
  simp only [liftRow, rows, sum_mul, mul_sum, sum_fiber]

theorem pair_edge (f : Vertex a 2 → K) (X Z : Vertex a 2) :
    (∑ i ∈ X.1, if i ∈ Z.1 then (f X-f Z)^2 else 0) = edge f X Z := by
  by_cases h : X = Z
  · subst Z; simp [edge]
  have e : X.1.filter (fun i => i ∈ Z.1) = X.1 ∩ Z.1 := by ext; simp
  have hlt : (X.1 ∩ Z.1).card < 2 := by
    apply lt_of_not_ge
    intro hge
    have eX : X.1 ∩ Z.1 = X.1 := eq_of_subset_of_card_le inter_subset_left (by rw [X.2.1]; exact hge)
    have eZ : X.1 ∩ Z.1 = Z.1 := eq_of_subset_of_card_le inter_subset_right (by rw [Z.2.1]; exact hge)
    exact h (Subtype.ext (eX.symm.trans eZ))
  have ha : Adj X Z ↔ (X.1 ∩ Z.1).card = 1 := by
    rw [adj_iff_diff]
    have he := card_sdiff_add_card_inter X.1 Z.1
    rw [X.2.1] at he; omega
  rw [← sum_filter, e, sum_const, edge, if_congr ha rfl rfl]
  split
  next h1 => simp [h1]
  next h1 => simp [show (X.1 ∩ Z.1).card = 0 by omega]

theorem fiber_energy (f : Vertex a 2 → K) :
    rawEnergy f = ∑ i : Point a, clique (fiber i) f := by
  simp only [rawEnergy, clique, div_eq_mul_inv, ← sum_mul]
  congr 1
  rw [sum_fiber (fun i X => ∑ Z ∈ fiber i, (f X-f Z)^2)]
  refine sum_congr rfl fun X _ => ?_
  simp only [fiber, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun Z _ => (pair_edge f X Z).symm)

theorem energy_formula [CharZero K] (f : Vertex a 2 → K) :
    rawEnergy f = (∑ X, (∑ i ∈ X.1, ((fiber i).card:K)) * (f X)^2) -
      ∑ i, (rows f i)^2 := by
  rw [fiber_energy]
  simp only [starIdentity _ _ (by norm_num : (2:K) ≠ 0), sum_sub_distrib, rows]
  simp only [mul_sum, sum_mul, sum_fiber]

variable [LinearOrder K] [IsStrictOrderedRing K]
theorem fiber_degree (X : Vertex a 2) :
    2*(a:K)+1 ≤ ∑ i ∈ X.1, ((fiber i).card:K) := by
  obtain ⟨i,j,hi,hj,rfl⟩ := pair_cases X
  have hn := ((partners_mem i j).mp hj).1
  simp only [pair, sum_insert (show i ∉ ({j} : Finset _) by simp [hn]), sum_singleton,
    fiber_card, if_pos hi]
  split <;> push_cast <;> linarith

theorem lift_bound (s : Point a → K) (hz : (∑ i, s i) = 0) :
    (∑ X, (liftRow s X)^2) ≤ (a:K) * ∑ i, (s i)^2 := by
  have h (i : Point a) :
      (∑ X ∈ fiber i, (liftRow s X)^2) ≤ ∑ j ∈ univ.erase i, (s i + s j)^2 := by
    have sub : partners i ⊆ univ.erase i := fun j hj =>
      mem_erase.mpr ⟨((partners_mem i j).mp hj).1.symm, mem_univ _⟩
    rw [fiber_sum]
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg sub
      (f := fun j => (s i + s j)^2) (fun _ _ _ => sq_nonneg _))
    refine sum_congr rfl fun j hj => ?_
    have hn := ((partners_mem i j).mp hj).1
    simp [hj, liftRow, pair, hn]
  have e (i : Point a) :
      (∑ j ∈ univ.erase i, (s i + s j)^2) =
      ((a:K)+2)*(s i)^2 + (∑ j, (s j)^2) - 4*(s i)^2 := by
    rw [eq_sub_iff_add_eq, show (4:K)*(s i)^2 = (s i+s i)^2 by ring,
      sum_erase_add _ _ (mem_univ _)]
    simp only [add_sq, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      hz, card_univ, Fintype.card_fin, Point, show slotCount a 2 = a + 2 by unfold slotCount; omega]
    push_cast
    ring
  have ht := sum_le_sum (s := univ) fun i _ => h i
  rw [double_sum (fun X => (liftRow s X)^2)] at ht
  simp only [e, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    card_univ, Fintype.card_fin, Point, show slotCount a 2 = a + 2 by unfold slotCount; omega] at ht
  push_cast at ht
  linarith only [ht]

theorem rows_bound (ha : 2 ≤ a) (f : Vertex a 2 → K) (hz : (∑ X, f X) = 0) :
    (∑ i, (rows f i)^2) ≤ (a:K) * squares f := by
  have hr : (∑ i, rows f i) = 0 := by unfold rows; rw [double_sum f, hz, mul_zero]
  have hb := lift_bound (rows f) hr
  have hm : (∑ X, liftRow (rows f) X * f X) = ∑ i, (rows f i)^2 := by
    rw [row_pairing]; simp only [sq]
  have hp : (0:K) ≤ ∑ X, (liftRow (rows f) X - (a:K)*f X)^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have e (X) : (liftRow (rows f) X - (a:K)*f X)^2 =
      (liftRow (rows f) X)^2 - 2*a*(liftRow (rows f) X * f X) + (a:K)^2*(f X)^2 := by ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, hm] at hp
  have h0 : (0:K) < a := by exact_mod_cast (show 0 < a by omega)
  apply le_of_mul_le_mul_left _ h0
  unfold squares
  linarith only [hp, hb]

theorem rank_two (ha : 2 ≤ a) : Poincare K a 2 := by
  apply from_center ha
  intro f hf
  have hd := sum_le_sum (s := univ) (fun X : Vertex a 2 => fun _ =>
    mul_le_mul_of_nonneg_right (fiber_degree (K:=K) X) (sq_nonneg (f X)))
  rw [← mul_sum] at hd
  have hb := rows_bound ha f hf
  rw [energy_formula]
  unfold squares at hb ⊢
  push_cast
  linarith only [hd, hb]

#print axioms energy_formula
#print axioms lift_bound
#print axioms rows_bound
#print axioms rank_two
end
end DyckGraph
