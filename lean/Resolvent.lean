import Certified
namespace DyckGraph
open Finset DyckStep
noncomputable section
variable {a r : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def shiftedLap (f : Vertex a r → K) (X : Vertex a r) :=
  lap f X - ((a:K)+r-1)*f X

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem shifted_sub (f g : Vertex a r → K) (t : K) (X : Vertex a r) :
    shiftedLap (fun Y => f Y - t*g Y) X = shiftedLap f X - t*shiftedLap g X := by
  have e (Y : Vertex a r) :
      (arc X Y:K)*(f X-t*g X-(f Y-t*g Y)) =
        (arc X Y:K)*(f X-f Y) - t*((arc X Y:K)*(g X-g Y)) := by ring
  simp only [shiftedLap, lap, e, sum_sub_distrib, ← mul_sum]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem shifted_symm (f g : Vertex a r → K) :
    (∑ X, shiftedLap f X * g X) = ∑ X, shiftedLap g X * f X := by
  simp only [shiftedLap, sub_mul, sum_sub_distrib]
  rw [lap_symm f g]
  congr 1
  congr 1 <;> exact sum_congr rfl (fun _ _ => by ring)

theorem defect_lap (ha : 2 ≤ a) (f : Vertex a r → K) :
    size K a r * defect f = (∑ X, shiftedLap f X * f X) +
      ((a:K)+r-1)*size K a r*(avg f)^2 := by
  have hh : (∑ X, shiftedLap f X * f X) =
      rawEnergy f - ((a:K)+r-1)*squares f := by
    simp only [shiftedLap, sub_mul, sum_sub_distrib, ← raw_lap, mul_assoc, ← sq, ← mul_sum, squares]
  rw [hh, squares_eq ha, defect, raw_eq ha]
  ring

theorem poisson_bound (ha : 2 ≤ a) (hP : Poincare K a r) (g : Vertex a r → K)
    (hg : ∀ X, shiftedLap g X = (potential X:K) - mu (a:K) r)
    (hz : (∑ X, g X) = 0) (hp : 0 < covariance g)
    (hv : covariance g ≤ C (a:K) r * weight K a r) : Estimate K a r := by
  intro f
  have hn := size_pos ha K r
  have hc (u : Vertex a r → K) :
      (∑ X, shiftedLap g X * u X) = size K a r * covariance u := by
    simp only [hg, sub_mul, sum_sub_distrib, ← mul_sum]
    rw [sum_avg ha u, sum_avg ha (fun X => (potential X:K)*u X), covariance]
    ring
  have hq (t : K) : 0 ≤ defect f - 2*t*covariance f + t^2*covariance g := by
    have hm : avg (fun X => f X - t*g X) = avg f := by simp [avg, sum_sub_distrib, ← mul_sum, hz]
    have he (X) : shiftedLap (fun Y => f Y - t*g Y) X * (f X - t*g X) =
        shiftedLap f X*f X - t*(shiftedLap f X*g X) - t*(shiftedLap g X*f X) +
        t^2*(shiftedLap g X*g X) := by rw [shifted_sub]; ring
    have hx : 0 ≤ size K a r * defect (fun X => f X - t*g X) :=
      mul_nonneg hn.le (sub_nonneg.mpr (hP _))
    rw [defect_lap ha, hm] at hx
    simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum] at hx
    rw [shifted_symm f g, hc f, hc g] at hx
    apply nonneg_of_mul_nonneg_right _ hn
    rw [mul_add, mul_sub, defect_lap ha f]
    linarith only [hx]
  have hJ : 0 ≤ defect f := sub_nonneg.mpr (hP _)
  refine ⟨hJ, le_trans ?_ (mul_le_mul_of_nonneg_right hv hJ)⟩
  rw [← sub_nonneg]
  convert mul_nonneg hp.le (hq (covariance f / covariance g)) using 1
  field_simp
  ring

#print axioms defect_lap
#print axioms poisson_bound
end
end DyckGraph
