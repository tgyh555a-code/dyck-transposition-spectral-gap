import TwinLayers
namespace DyckGraph
open Finset DyckStep
noncomputable section
open scoped Classical

variable {r : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable (hr : 1 ≤ r)
local notation "h₂" => (by decide : 2 ≤ (2:ℕ))
local notation "h₃" => (by decide : 2 ≤ (3:ℕ))
local notation "hs" => (Nat.succ_pos r)

def L (X : Vertex 2 r) : Vertex 2 (r+1) := absent h₂ hs (forceHead X)
def R (X : Vertex 2 r) : Vertex 2 (r+1) := present h₂ hs (absent h₃ hr X)
def B (Y : Vertex 4 (r-1)) : Vertex 2 (r+1) := present h₂ hs (present h₃ hr Y)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem twin_sum (f : Vertex 2 (r+1) → K) :
    ∑ V, f V = (∑ X, f (L X)) + (∑ X, f (R hr X)) + ∑ Y, f (B hr Y) := by
  erw [sum_layers h₂ hs, ← Equiv.sum_comp (forceEquiv hr) (fun X => f (absent h₂ hs X)),
    sum_layers h₃ hr (fun Y => f (present h₂ hs Y)), add_assoc]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem force_energy (f : Vertex 1 (r+1) → K) (hr : 1 ≤ r) :
    rawEnergy f = rawEnergy (f ∘ forceHead) := by
  unfold rawEnergy
  rw [← Equiv.sum_comp (forceEquiv hr) (fun X => ∑ Z, edge f X Z)]
  congr 1
  apply sum_congr rfl
  intro X _
  rw [← Equiv.sum_comp (forceEquiv hr)]
  change ∑ Z, edge f (forceHead X) (forceHead Z) = _
  simp only [edge, adj_force, Function.comp_apply]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem twin_cross (f : Vertex 2 (r+1) → K) :
    crossEnergy h₂ hs (f ∘ absent h₂ hs) (f ∘ present h₂ hs) =
    (∑ X, (f (L X)-f (R hr X))^2) + crossEnergy h₃ hr (f ∘ L) (f ∘ B hr) := by
  have h (g : Vertex 1 (r+1) → K) (Y : Vertex 3 r) :
      (∑ X ∈ leaves h₂ hs Y, g X) =
      ∑ X, if forceHead X ∈ leaves h₂ hs Y then g (forceHead X) else 0 := by
    have e : leaves h₂ hs Y = univ.filter (fun X => X ∈ leaves h₂ hs Y) := by ext; simp
    conv => lhs; rw [e, sum_filter, ← Equiv.sum_comp (forceEquiv hr)]
    rfl
  unfold crossEnergy
  erw [sum_layers h₃ hr]
  simp_rw [h, matched hr, cloned hr]
  simp only [sum_ite_eq, mem_univ, if_true, Function.comp_apply]
  simp_rw [← sum_filter]
  have e (Y : Vertex 4 (r-1)) : univ.filter (fun X => X ∈ leaves h₃ hr Y) =
      leaves h₃ hr Y := by ext; simp
  simp only [e, L, B, R]

theorem twin_energy (f : Vertex 2 (r+1) → K) :
    rawEnergy f = rawEnergy (f ∘ L) + rawEnergy (f ∘ R hr) + rawEnergy (f ∘ B hr) +
      crossEnergy h₃ hr (f ∘ L) (f ∘ B hr) + crossEnergy h₃ hr (f ∘ R hr) (f ∘ B hr) +
      ∑ X, (f (L X) - f (R hr X))^2 := by
  rw [raw_split h₂ hs, force_energy _ hr, raw_split h₃ hr, twin_cross hr]
  simp only [Function.comp_def, L, R, B]
  ring

def midpoint (u v : Vertex 2 r → K) := fun X => (u X + v X)/2
def spread (u v : Vertex 2 r → K) := ∑ X, ((u X - v X)/2)^2
def squares {a : ℕ} (f : Vertex a r → K) := ∑ X, (f X)^2

theorem midpoint_energy (u v : Vertex 2 r → K) :
    2*rawEnergy (midpoint u v) ≤ rawEnergy u + rawEnergy v := by
  simp only [rawEnergy, ← add_div, ← mul_div_assoc, mul_sum, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  unfold edge
  split
  · unfold midpoint
    nlinarith only [sq_nonneg (u i-u j-(v i-v j))]
  · simp

theorem midpoint_cross (u v : Vertex 2 r → K) (g : Vertex 4 (r-1) → K) :
    crossEnergy h₃ hr u g + crossEnergy h₃ hr v g =
      2*crossEnergy h₃ hr (midpoint u v) g + 2*r*spread u v := by
  have e := sum_left h₃ hr (fun X => ((u X - v X)/2)^2)
  change _ = (r:K) * spread u v at e
  rw [mul_assoc (2:K) (r:K), ← e]
  simp only [crossEnergy, mul_sum, ← sum_add_distrib, midpoint]
  exact sum_congr rfl fun Y _ => sum_congr rfl fun X _ => by ring

theorem twin_lower (f : Vertex 2 (r+1) → K) :
    let F := midpoint (f ∘ L) (f ∘ R hr)
    let G := f ∘ B hr
    2*rawEnergy F + rawEnergy G + 2*crossEnergy h₃ hr F G +
      ((r:K)+2)*(2*spread (f ∘ L) (f ∘ R hr)) ≤ rawEnergy f := by
  have e : (∑ X, (f (L X) - f (R hr X))^2) = 4 * spread (f ∘ L) (f ∘ R hr) := by
    simp only [spread, Function.comp_apply, mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [twin_energy hr f, e]
  dsimp only
  linarith only [midpoint_energy (f ∘ L) (f ∘ R hr),
    midpoint_cross hr (f ∘ L) (f ∘ R hr) (f ∘ B hr)]

#print axioms twin_sum
#print axioms twin_energy
#print axioms twin_lower
end
end DyckGraph
