import Energy
namespace DyckGraph
open Finset DyckStep
noncomputable section
variable {a r : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem sum_avg (ha : 2 ≤ a) (f : Vertex a r → K) :
    ∑ X, f X = size K a r * avg f := by
  unfold avg
  rw [mul_div_cancel₀ _ (size_pos ha K r).ne']

theorem raw_eq (ha : 2 ≤ a) (f : Vertex a r → K) :
    rawEnergy f = size K a r * energy f := by
  unfold energy
  rw [mul_div_cancel₀ _ (size_pos ha K r).ne']

theorem avg_potential (ha : 2 ≤ a) (r : ℕ) :
    avg (fun X : Vertex a r => (potential X : K)) = mu (a:K) r := by
  unfold avg
  rw [potential_mass K a r ha, mul_div_cancel_right₀ _ (size_pos ha K r).ne']

variable (ha : 3 ≤ a) (hr : 1 ≤ r)
include ha

theorem avg_split (f : Vertex a r → K) :
    avg f = p (a:K) r * avg (f ∘ absent (by omega : 2 ≤ a) hr) +
      w (a:K) r * avg (f ∘ present (by omega : 2 ≤ a) hr) := by
  have h : 2 ≤ a := by omega
  erw [← mul_right_inj' (size_pos h K r).ne', ← sum_avg h, sum_layers h hr,
    sum_avg (by omega : 2 ≤ a-1) (f ∘ absent h hr),
    sum_avg (by omega : 2 ≤ a+1) (f ∘ present h hr),
    (layer_weights K h hr).1, (layer_weights K h hr).2]
  ring

theorem energy_split (f : Vertex a r → K) :
    energy f = p (a:K) r * energy (f ∘ absent (by omega : 2 ≤ a) hr) +
      w (a:K) r * energy (f ∘ present (by omega : 2 ≤ a) hr) +
      (size K a r)⁻¹ * crossEnergy (by omega : 2 ≤ a) hr
        (f ∘ absent (by omega : 2 ≤ a) hr) (f ∘ present (by omega : 2 ≤ a) hr) := by
  have h : 2 ≤ a := by omega
  rw [energy, raw_split h hr, raw_eq (by omega : 2 ≤ a-1), raw_eq (by omega : 2 ≤ a+1)]
  rw [(layer_weights K h hr).1, (layer_weights K h hr).2]
  have hn := (size_pos h K r).ne'
  field_simp
  ring

variable (h3 : 3 ≤ r)
include h3
theorem variance_split (f : Vertex a r → K) :
    let F := f ∘ absent (by omega : 2 ≤ a) (by omega : 1 ≤ r)
    let G := f ∘ present (by omega : 2 ≤ a) (by omega : 1 ≤ r)
    variance f = p (a:K) r * variance F + w (a:K) r * variance G +
      p (a:K) r * w (a:K) r * (avg F - avg G)^2 := by
  have hr : 1 ≤ r := by omega
  have h := (splitMeans (by exact_mod_cast ha : (3:K) ≤ a)
    (by exact_mod_cast h3 : (3:K) ≤ r)).2.1
  have hw : w (a:K) r = 1 - p (a:K) r := by linarith
  dsimp only [variance]
  rw [avg_split ha hr, avg_split ha hr f, hw]
  simp only [Function.comp_def]
  ring

theorem covariance_split (f : Vertex a r → K) :
    let F := f ∘ absent (by omega : 2 ≤ a) (by omega : 1 ≤ r)
    let G := f ∘ present (by omega : 2 ≤ a) (by omega : 1 ≤ r)
    covariance f = p (a:K) r * covariance F + w (a:K) r * covariance G +
      u (a:K) r * (avg F - avg G) := by
  have hr : 1 ≤ r := by omega
  have h : 2 ≤ a := by omega
  obtain ⟨hH, hp, _, hm, hu, _⟩ := splitMeans (by exact_mod_cast ha : (3:K) ≤ a)
    (by exact_mod_cast h3 : (3:K) ≤ r)
  have hw : w (a:K) r = 1 - p (a:K) r := by linarith
  let F := f ∘ absent h hr
  have hF : avg (fun X => (potential (absent h hr X) : K) * F X) =
      avg (fun X => (potential X:K) * F X) + avg F := by
    simp only [potential_absent ha hr, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, avg, sum_add_distrib, add_div]
  dsimp only [covariance]
  rw [avg_split ha hr, avg_split ha hr f]
  simp only [Function.comp_def, potential_present ha hr]
  unfold F at hF
  simp only [Function.comp_def] at hF
  rw [hF, ← hm, hu, hw, hH]
  simp only [Nat.cast_add, Nat.cast_sub hr, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
  ring

#print axioms avg_potential
#print axioms avg_split
#print axioms energy_split
#print axioms variance_split
#print axioms covariance_split
end
end DyckGraph
