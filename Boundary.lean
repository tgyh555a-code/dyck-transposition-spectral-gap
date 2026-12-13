import Scalar

namespace DyckStep
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

set_option maxHeartbeats 1800000

theorem columnThree {r : K} (hr : 8 ≤ r) :
    F 3 r 0 (Y 4 (r-1)) = (r-2)*(2*r+5)/((r+1)*(2*r-7)) := by
  have r0 : 0 < r := by linarith
  have r1 : 0 < r-1 := by linarith
  have e : 0 < 2*r-7 := by linarith
  have t : 0 < 3+2*r-1 := by linarith
  have Z : Y 4 (r-1) = (r+4)/(3*(r-1)) := by unfold Y; field_simp; ring
  unfold F beta delta
  rw [mul_zero,zero_add,Z,odds _ _ (by positivity)]
  rw [show 3*(r-1)-(r+4) = 2*r-7 by ring]
  field_simp
  ring

theorem columnFour {r : K} (hr : 8 ≤ r) :
    F 4 r (F 3 r 0 (Y 4 (r-1))) (Y 5 (r-1)) ≤ Y 4 r := by
  have r0 : 0 < r := by linarith
  have r1 : 0 < r-1 := by linarith
  have e : 0 < 2*r-7 := by linarith
  have e' : 0 < 5*r-11 := by linarith
  have t : 0 < 4+2*r-1 := by linarith
  have x : 0 ≤ r-8 := by linarith
  have Z : Y 5 (r-1) = (r+5)/(6*(r-1)) := by unfold Y; field_simp; ring
  rw [columnThree hr]
  unfold F alpha beta delta
  rw [Z,odds _ _ (by positivity),show 6*(r-1)-(r+5) = 5*r-11 by ring, ← sub_nonneg]
  have pos : 0 ≤ (26*(r-8)^4+697*(r-8)^3+6393*(r-8)^2+22389*(r-8)+21483) /
      (3*r*(r+1)*(2*r-7)*(2*r+3)*(5*r-11)) := div_nonneg (by positivity) (by positivity)
  unfold Y
  convert pos using 1
  field_simp
  ring

#print axioms columnThree
#print axioms columnFour
end DyckStep

