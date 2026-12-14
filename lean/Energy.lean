import Weights

namespace DyckGraph
open Finset DyckStep
noncomputable section
open scoped Classical
variable {a r : ℕ} {K : Type*} [Field K]

def edge (f : Vertex a r → K) (X Z : Vertex a r) :=
  if Adj X Z then (f X - f Z)^2 else 0

def rawEnergy (f : Vertex a r → K) := (∑ X, ∑ Z, edge f X Z) / 2

def energy (f : Vertex a r → K) := rawEnergy f / size K a r

def avg (f : Vertex a r → K) := (∑ X, f X) / size K a r

def variance (f : Vertex a r → K) := avg (fun X => (f X)^2) - (avg f)^2

def covariance (f : Vertex a r → K) :=
  avg (fun X => (potential X:K) * f X) - mu (a:K) r * avg f

def defect (f : Vertex a r → K) := energy f - ((a:K)+r-1)*variance f

def Moments (a r : ℕ) (J v : K) : Prop :=
  ∃ f : Vertex a r → K, J = defect f ∧ v = covariance f

theorem edge_symm (f : Vertex a r → K) (X Z : Vertex a r) :
    edge f X Z = edge f Z X := by
  have h : Adj X Z ↔ Adj Z X := ⟨adj_symm, adj_symm⟩
  simp only [edge, h, sub_sq_comm (f X) (f Z)]

variable (ha : 2 ≤ a) (hr : 1 ≤ r)

def crossEnergy (f : Vertex (a-1) r → K) (g : Vertex (a+1) (r-1) → K) :=
  ∑ Y, ∑ X ∈ leaves ha hr Y, (f X - g Y)^2

theorem raw_split [CharZero K] (f : Vertex a r → K) : rawEnergy f =
    rawEnergy (f ∘ absent ha hr) + rawEnergy (f ∘ present ha hr) +
    crossEnergy ha hr (f ∘ absent ha hr) (f ∘ present ha hr) := by
  have hAB : (∑ X, ∑ Y, edge f (absent ha hr X) (present ha hr Y)) =
      crossEnergy ha hr (f ∘ absent ha hr) (f ∘ present ha hr) := by
    rw [sum_comm]
    simp only [crossEnergy, leaves, sum_filter, Function.comp_apply, edge, cross_iff]
  have hBA : (∑ Y, ∑ X, edge f (present ha hr Y) (absent ha hr X)) =
      crossEnergy ha hr (f ∘ absent ha hr) (f ∘ present ha hr) := by
    rw [sum_comm]
    simp_rw [edge_symm f (present ha hr _) (absent ha hr _)]
    exact hAB
  have hA (X Z) : edge f (absent ha hr X) (absent ha hr Z) =
      edge (f ∘ absent ha hr) X Z := by simp only [edge, adj_absent, Function.comp_apply]
  have hB (Y W) : edge f (present ha hr Y) (present ha hr W) =
      edge (f ∘ present ha hr) Y W := by simp only [edge, adj_present, Function.comp_apply]
  unfold rawEnergy
  rw [sum_layers ha hr]
  simp_rw [sum_layers ha hr (edge f _)]
  simp only [sum_add_distrib, hA, hB, hAB, hBA]
  ring

theorem mesh_count (X Z : Vertex (a-1) r) (f : Vertex (a-1) r → K) :
    (∑ Y, if X ∈ leaves ha hr Y then
      (if Z ∈ leaves ha hr Y then (f X - f Z)^2 else 0) else 0) = edge f X Z := by
  by_cases h : X = Z
  · subst Z; simp [edge]
  have eq : (∑ Y, if X ∈ leaves ha hr Y then
      (if Z ∈ leaves ha hr Y then (f X - f Z)^2 else 0) else 0) =
      ∑ _Y ∈ centers ha hr X ∩ centers ha hr Z, (f X - f Z)^2 := by
    rw [← sum_filter, ← sum_filter]
    congr 1
    ext Y
    simp only [mem_filter, mem_univ, true_and, mem_inter, mem_centers, mem_leaves]
  rw [eq, sum_const, common_card ha hr X Z h]
  unfold edge
  split <;> simp

theorem clique_energy (f : Vertex (a-1) r → K) (g : Vertex (a+1) (r-1) → K) :
    (∑ Y, clique (leaves ha hr Y) (fun X => f X - g Y)) = rawEnergy f := by
  have hdiff (X Z Y) : f X - g Y - (f Z - g Y) = f X - f Z := by ring
  have swap (Y) : (∑ X ∈ leaves ha hr Y, ∑ Z ∈ leaves ha hr Y, (f X - f Z)^2) =
      ∑ X, ∑ Z, if X ∈ leaves ha hr Y then
        (if Z ∈ leaves ha hr Y then (f X - f Z)^2 else 0) else 0 := by
    have e : leaves ha hr Y = univ.filter (fun X => X ∈ leaves ha hr Y) := by ext; simp
    conv => lhs; rw [e]
    simp only [sum_filter]
    apply sum_congr rfl
    intro X _
    by_cases h : X ∈ leaves ha hr Y <;> simp [h]
  simp only [clique, hdiff, swap, rawEnergy, div_eq_mul_inv, ← sum_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro X _
  rw [sum_comm]
  exact sum_congr rfl (fun Z _ => mesh_count ha hr X Z f)

def starFamily (f : Vertex (a-1) r → K) (g : Vertex (a+1) (r-1) → K)
    (c : K) : Stars K where
  Center := Vertex (a+1) (r-1)
  Leaf := Vertex (a-1) r
  centers := univ
  leaves := leaves ha hr
  v Y X := f X - g Y
  norm := c

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem star_valid (f : Vertex (a-1) r → K) (g : Vertex (a+1) (r-1) → K)
    {c : K} (hc : 0 ≤ c) :
    (starFamily ha hr f g c).valid ((a:K)+r-2) := by
  refine ⟨hc, fun Y _ => ?_⟩
  change ((leaves ha hr Y).card:K) ≤ _
  rw [leaves_card, le_sub_iff_add_le]
  have h := potential_le Y
  unfold slotCount at h
  exact_mod_cast (show potential Y + 2 ≤ a + r by omega)

#print axioms raw_split
#print axioms clique_energy
#print axioms star_valid
end
end DyckGraph
