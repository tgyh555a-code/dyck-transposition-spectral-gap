import Mixture
namespace DyckGraph
open Finset DyckStep
noncomputable section
variable {r : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
local notation "h₂" => (by decide : 2 ≤ (2:ℕ))
local notation "h₃" => (by decide : 2 ≤ (3:ℕ))
local notation "h₄" => (by decide : 2 ≤ (4:ℕ))

variable (hr : 1 ≤ r)
variable (F : Vertex 2 r → K) (G : Vertex 4 (r-1) → K) (t : K)

def joinLayers (Z : Vertex 3 r) := Sum.elim F G ((layerEquiv h₃ hr).symm Z)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem join_left : joinLayers hr F G ∘ absent h₃ hr = F := by
  funext X
  change Sum.elim F G ((layerEquiv h₃ hr).symm ((layerEquiv h₃ hr) (.inl X))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem join_right : joinLayers hr F G ∘ present h₃ hr = G := by
  funext Y
  change Sum.elim F G ((layerEquiv h₃ hr).symm ((layerEquiv h₃ hr) (.inr Y))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem joined_defect :
    (1+ratio K r)*defect (joinLayers hr F G) = twinTerm F G +
      crossEnergy h₃ hr F G / size K 2 r -
      ((r:K)+2)*ratio K r/(1+ratio K r)*(avg F-avg G)^2 := by
  have hn := size_pos h₂ K r
  have hp := ratio_pos (K:=K) r
  have hc : size K 3 r = (1+ratio K r)*size K 2 r := by
    have e : size K 3 r = size K 2 r + size K 4 (r-1) := size_layers h₃ hr K
    rw [e, size_B]
    ring
  let f := joinLayers hr F G
  have hs : (∑ X, f X) = size K 2 r * (1*avg F+ratio K r*avg G) := by
    rw [sum_layers h₃ hr]
    change (∑ X, (joinLayers hr F G ∘ absent h₃ hr) X) +
        (∑ Y, (joinLayers hr F G ∘ present h₃ hr) Y) = _
    rw [join_left, join_right, sum_avg h₂ F, sum_avg h₄ G, size_B]
    ring
  have hq : squares f = size K 2 r *
      (1*(variance F+(avg F)^2)+ratio K r*(variance G+(avg G)^2))+0 := by
    rw [squares, sum_layers h₃ hr]
    change squares (joinLayers hr F G ∘ absent h₃ hr) +
        squares (joinLayers hr F G ∘ present h₃ hr) = _
    rw [join_left, join_right, squares_eq h₂ F, squares_eq h₄ G, size_B]
    ring
  rw [mixture f hn (by positivity) hc hs hq]
  unfold f twinTerm
  rw [raw_split h₃ hr, join_left, join_right, raw_eq h₂ F, raw_eq h₄ G, size_B]
  push_cast
  field_simp
  ring

def translate (X : Vertex 2 r) := F X + t

theorem translated :
    energy (translate F t) = energy F ∧ avg (translate F t) = avg F + t ∧
      variance (translate F t) = variance F := by
  have hn := size_pos h₂ K r
  have hm : avg (translate F t) = avg F + t := by
    simp only [translate, avg, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ]
    change (_ + size K 2 r*t) / _ = _
    field_simp
    ring
  refine ⟨?_, hm, ?_⟩
  · simp only [energy, rawEnergy, edge, translate, add_sub_add_right_eq_sub]
  · rw [variance, hm, variance]
    have h : squares (translate F t) = squares F + 2*t*(∑ X, F X) + size K 2 r*t^2 := by
      unfold squares
      rw [mul_sum, show size K 2 r*t^2 = ∑ _X : Vertex 2 r, t^2 by simp [size],
        ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun _ _ => by unfold translate; ring)
    change squares (translate F t) / size K 2 r - _ = squares F / size K 2 r - _
    rw [h, sum_avg h₂ F]
    field_simp
    ring

def offset := (starFamily h₃ hr F G (size K 2 r)⁻¹).first

theorem shifted_cross :
    crossEnergy h₃ hr (translate F t) G / size K 2 r =
      cross ((r:K)+1) (crossEnergy h₃ hr F G / size K 2 r) (offset hr F G) t := by
  have hn := size_pos h₂ K r
  let D := starFamily h₃ hr F G (size K 2 r)⁻¹
  have hm : D.mass = (r:K) := by
    unfold D
    rw [star_mass]
    change (size K 2 r)⁻¹ * ((r:K) * size K 2 r) = _
    field_simp
  have he : crossEnergy h₃ hr (translate F t) G =
      crossEnergy h₃ hr F G + 2*t*(∑ Y, ∑ X ∈ leaves h₃ hr Y, (F X - G Y)) +
        (∑ Y, ((leaves h₃ hr Y).card:K))*t^2 := by
    simp only [crossEnergy, mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun Y _ => ?_
    rw [show ((leaves h₃ hr Y).card:K)*t^2 = ∑ _X ∈ leaves h₃ hr Y, t^2 by simp,
      ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold translate; ring
  rw [he, cross, add_sub_cancel_right]
  have eq : (size K 2 r)⁻¹ * (∑ Y, ((leaves h₃ hr Y).card:K)) = r := hm
  unfold offset Stars.first
  simp only [starFamily, div_eq_mul_inv]
  rw [← eq]
  ring

theorem shifted_stars :
    CloneStar ((r:K)+1) (energy F)
      (cross ((r:K)+1) (crossEnergy h₃ hr F G / size K 2 r) (offset hr F G) t) := by
  have hn := size_pos h₂ K r
  refine ⟨starFamily h₃ hr (translate F t) G (size K 2 r)⁻¹, ?_, ?_, ?_⟩
  · convert star_valid h₃ hr (translate F t) G (inv_nonneg.mpr hn.le) using 1
    push_cast
    ring
  · rw [star_mesh, raw_eq h₂ (translate F t), (translated F t).1,
      inv_mul_cancel_left₀ hn.ne']
  · rw [← shifted_cross, div_eq_mul_inv, mul_comm]
    rfl

#print axioms joined_defect
#print axioms shifted_cross
#print axioms shifted_stars
end
end DyckGraph
