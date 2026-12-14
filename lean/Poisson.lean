import Witness
namespace DyckGraph
open Finset DyckStep
noncomputable section
variable {a : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem residual_symm (f g : Vertex a 2 → K) :
    (∑ X, residual f X * g X) = ∑ X, residual g X * f X := by
  simp only [residual, sub_mul, sum_sub_distrib, row_pairing]
  congr 1
  · exact sum_congr rfl (fun _ _ => by ring)
  · exact sum_congr rfl (fun _ _ => mul_comm _ _)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem residual_sub (f g : Vertex a 2 → K) (t : K) (X : Vertex a 2) :
    residual (fun Y => f Y - t*g Y) X = residual f X - t*residual g X := by
  simp only [residual, liftRow, rows, sum_sub_distrib, ← mul_sum]
  ring

theorem defect_eq (ha : 2 ≤ a) (f : Vertex a 2 → K) :
    size K a 2 * defect f = (∑ X, residual f X * f X) +
      ((a:K)+1)*size K a 2*(avg f)^2 := by
  have hh : (∑ X, residual f X * f X) =
      rawEnergy f - ((a:K)+1)*squares f := by
    simp only [residual, sub_mul, sum_sub_distrib, row_pairing, coeff, energy_formula,
      squares, ← mul_assoc]
    simp only [mul_assoc, ← sq, ← mul_sum]
    ring
  rw [hh, squares_eq ha, defect, raw_eq ha]
  push_cast
  ring

theorem residual_cov (ha : 2 ≤ a) (g : Vertex a 2 → K)
    (hg : ∀ X, residual g X = (potential X:K) - mu (a:K) 2) (f : Vertex a 2 → K) :
    (∑ X, residual g X * f X) = size K a 2 * covariance f := by
  simp only [hg, sub_mul, sum_sub_distrib, ← mul_sum]
  rw [sum_avg ha f, sum_avg ha (fun X => (potential X:K)*f X), covariance]
  push_cast
  ring

theorem poisson_shift (ha : 5 ≤ a) (f : Vertex a 2 → K) (t : K) :
    let g : Vertex a 2 → K := tableFn (witness (a:K))
    defect (fun X => f X - t*g X) =
      defect f - 2*t*covariance f + t^2*(C (a:K) 2 * rankRatio (a:K)) := by
  let g : Vertex a 2 → K := tableFn (witness (a:K))
  have h : 2 ≤ a := by omega
  have hg : (∀ X, residual g X = (potential X:K) - mu (a:K) 2) ∧
      (∑ X, g X) = 0 ∧ covariance g = C (a:K) 2 * rankRatio (a:K) := witness_spec ha
  have hm : avg (fun X => f X - t*g X) = avg f := by
    simp [avg, sum_sub_distrib, ← mul_sum, hg.2.1]
  have he (X) : residual (fun Y => f Y - t*g Y) X * (f X - t*g X) =
      residual f X*f X - t*(residual f X*g X) - t*(residual g X*f X) +
      t^2*(residual g X*g X) := by rw [residual_sub]; ring
  change defect (fun X => f X - t*g X) = _
  rw [← mul_right_inj' (size_pos h K 2).ne', defect_eq h, hm]
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [residual_symm f g, residual_cov h g hg.1 f, residual_cov h g hg.1 g, hg.2.2,
    mul_add, mul_sub, defect_eq h f]
  ring

theorem poisson (a : ℕ) (J v : K) (ha : 5 ≤ a) (hm : Moments a 2 J v) (t : K) :
    ∃ v', Moments a 2 (J-2*t*v+t^2*(C (a:K) 2 * rankRatio (a:K))) v' := by
  obtain ⟨f, rfl, rfl⟩ := hm
  exact ⟨_, ⟨_, (poisson_shift ha f t).symm, rfl⟩⟩

theorem low (a r : ℕ) (J v : K) (ha : 2 ≤ a) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hm : Moments a r J v) : 0 ≤ J := by
  obtain ⟨f, rfl, _⟩ := hm
  apply sub_nonneg.mpr
  have : r = 1 ∨ r = 2 := by omega
  rcases this with rfl|rfl
  · exact rank_one ha f
  · exact rank_two ha f

theorem rank_two_bound (ha : 5 ≤ a) : Estimate K a 2 := by
  intro f
  have h : (5:K) ≤ a := by exact_mod_cast ha
  have hJ : 0 ≤ defect f := sub_nonneg.mpr (rank_two (by omega : 2 ≤ a) f)
  refine ⟨hJ, ?_⟩
  rw [plain a 2 ha]
  push_cast
  have hb : (covariance f)^2 ≤ C (a:K) 2 * rankRatio (a:K) * defect f := by
    apply poissonIneq h
    intro t
    rw [← poisson_shift ha f t]
    exact sub_nonneg.mpr (rank_two (by omega : 2 ≤ a) _)
  exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rankTwo h)
    (cPos (by linarith : (3:K) ≤ a) (le_refl (2:K))).le) hJ)

#print axioms poisson_shift
#print axioms poisson
#print axioms low
#print axioms rank_two_bound
end
end DyckGraph
