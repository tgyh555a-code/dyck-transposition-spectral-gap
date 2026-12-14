import Moments
namespace DyckGraph
open Finset DyckStep
noncomputable section
variable {a r : ℕ} {K : Type*} [Field K]

theorem star_first (ha : 2 ≤ a) (hr : 1 ≤ r)
    (F : Vertex (a-1) r → K) (G : Vertex (a+1) (r-1) → K) (c : K) :
    (starFamily ha hr F G c).first =
      c * ((r:K) * (∑ X, F X) - ∑ Y, (potential Y:K) * G Y) := by
  simp only [Stars.first, starFamily, sum_sub_distrib, sum_left, sum_right]

theorem star_mass (ha : 2 ≤ a) (hr : 1 ≤ r)
    (F : Vertex (a-1) r → K) (G : Vertex (a+1) (r-1) → K) (c : K) :
    (starFamily ha hr F G c).mass = c * ((r:K) * size K (a-1) r) := by
  simp only [Stars.mass, starFamily, leaves_card, balance ha hr K]

theorem star_mesh (ha : 2 ≤ a) (hr : 1 ≤ r)
    (F : Vertex (a-1) r → K) (G : Vertex (a+1) (r-1) → K) (c : K) :
    (starFamily ha hr F G c).mesh = c * rawEnergy F := by
  simp only [Stars.mesh, starFamily, clique_energy]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem split_data (ha : 3 ≤ a) (hr : 3 ≤ r) (f : Vertex a r → K) :
    let F := f ∘ absent (by omega : 2 ≤ a) (by omega : 1 ≤ r)
    let G := f ∘ present (by omega : 2 ≤ a) (by omega : 1 ≤ r)
    SplitData (a:K) r (defect F) (defect G) (covariance G)
      (avg F - avg G) (defect f) := by
  have h : 2 ≤ a := by omega
  have k : 1 ≤ r := by omega
  have ha' : 2 ≤ a-1 := by omega
  have hb' : 2 ≤ a+1 := by omega
  have hn := size_pos h K r
  obtain ⟨hH, _, hp, _⟩ := splitMeans (by exact_mod_cast ha : (3:K) ≤ a)
    (by exact_mod_cast hr : (3:K) ≤ r)
  obtain ⟨hA, hB⟩ := layer_weights K h k
  let F := f ∘ absent h k
  let G := f ∘ present h k
  let D := starFamily h k F G (size K a r)⁻¹
  refine ⟨D, energy F, variance F, star_valid h k F G (inv_nonneg.mpr hn.le),
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold D
    rw [star_mesh, raw_eq ha', hA]
    field_simp
    ring
  · change D.first = _ * (_ * (avg F - avg G) - covariance G)
    unfold D covariance
    rw [star_first, sum_avg ha' F, sum_avg hb' (fun Y => (potential Y:K)*G Y), hA, hB,
      Nat.cast_add, Nat.cast_sub k, Nat.cast_one, ← hH]
    have he : (r:K) * (p (a:K) r * size K a r * avg F) =
        w (a:K) r * H (a:K) r * size K a r * avg F := by rw [← hp]; ring
    rw [he]
    field_simp
    ring
  · unfold D
    rw [star_mass, hA, ← hp]
    field_simp
    ring
  · change defect F = _
    unfold defect
    rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    ring
  · change defect f = _ * (energy F - _ * variance F) + _ * defect G +
        (size K a r)⁻¹ * crossEnergy h k F G - _ * (avg F - avg G)^2
    rw [defect, energy_split ha k, variance_split ha hr, defect]
    simp only [Nat.cast_add, Nat.cast_sub k, Nat.cast_one, F, G]
    ring

theorem split (a r : ℕ) (J v : K) (ha : 3 ≤ a) (hr : 3 ≤ r) (hm : Moments a r J v) :
    ∃ JA x JB z d : K, Moments (a-1) r JA x ∧ Moments (a+1) (r-1) JB z ∧
      v = p (a:K) r*x + w (a:K) r*z + u (a:K) r*d ∧
      SplitData (a:K) r JA JB z d J := by
  obtain ⟨f, rfl, rfl⟩ := hm
  let F := f ∘ absent (by omega : 2 ≤ a) (by omega : 1 ≤ r)
  let G := f ∘ present (by omega : 2 ≤ a) (by omega : 1 ≤ r)
  exact ⟨_, _, _, _, avg F - avg G, ⟨F, rfl, rfl⟩, ⟨G, rfl, rfl⟩,
    covariance_split ha hr f, split_data ha hr f⟩

def Estimate (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a r : ℕ) : Prop := ∀ f : Vertex a r → K, Bound a r (defect f) (covariance f)

theorem oneSlot_concrete (ha : 3 ≤ a) (hr : 3 ≤ r) (hs : ¬ Small a r)
    (hA : Estimate K (a-1) r) (hB : Estimate K (a+1) (r-1)) : Estimate K a r := by
  intro f
  unfold Small at hs
  exact oneSlot a r ha hr (by omega) (by omega)
    (hA _) (hB _) (covariance_split ha hr f)
    (fromStars (by exact_mod_cast ha) (by exact_mod_cast hr) (split_data ha hr f))

#print axioms split_data
#print axioms split
#print axioms oneSlot_concrete
end
end DyckGraph
