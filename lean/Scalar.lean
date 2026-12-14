import Covariance
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.NormNum

/-! The rational comparison used in Section 4, over any linearly ordered field.
The inequalities apply to continuous parameters inside the two main regions.
The discrete exceptions are handled separately. -/
namespace DyckStep
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Y (a r : K) := 2*(a+r+1) / (r*(a-1)*(a-2))
def alpha (a r : K) := a*(a-3)^2*(a+r-1) / ((a-2)^2*(a-1)*(a+2*r-1))
def beta (a r : K) := 4*(a+r-1) / ((a-2)^2*(a-1)^2*(r-1))
def delta (a r : K) := a*(a+1)*(a*r-a-3*r+1)^2 / ((a-2)^2*(a-1)^2*(r-1)*(a+2*r-1))
def F (a r l z : K) := alpha a r * l + beta a r + delta a r * (z/(1-z))

omit [IsStrictOrderedRing K] in
theorem odds (u v : K) (hv : 0 < v) : (u/v)/(1-u/v) = u/(v-u) := by
  rw [← div_self hv.ne', ← sub_div, div_div_div_cancel_right₀ hv.ne']

theorem rankTwo {a : K} (ha : 5 ≤ a) :
    (a^3+a^2+32*a+24)/((a-2)^2*(a+2)*(a+3)) ≤ Y a 2 := by
  have a0 : 0 < a := by linarith
  have a1 : 0 < a-1 := by linarith
  have a2 : 0 < a-2 := by linarith
  have a5 : 0 ≤ a-5 := by linarith
  unfold Y
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
  convert (show 0 ≤ 4*(a-2)*(3*(a-5)^3+32*(a-5)^2+87*(a-5)+4) by positivity) using 1
  ring

theorem yRange {a r : K} (ha : 4 ≤ a) (hr : 2 ≤ r) (h : 5 ≤ a ∨ 3 ≤ r) :
    0 ≤ Y a r ∧ Y a r < 1 := by
  have a0 : 0 < a := by linarith
  have a1 : 0 < a-1 := by linarith
  have a2 : 0 < a-2 := by linarith
  have r0 : 0 < r := by linarith
  unfold Y
  refine ⟨div_nonneg (by positivity) (by positivity), (div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [← sub_pos]
  rcases h with h|h
  · have x : 0 ≤ a-5 := by linarith
    have y : 0 ≤ r-2 := by linarith
    convert (show 0 < (r-2)*((a-5)^2+7*(a-5)+10)+2*(a-5)^2+12*(a-5)+8 by positivity) using 1
    ring
  · have x : 0 ≤ a-4 := by linarith
    have y : 0 ≤ r-3 := by linarith
    convert (show 0 < (r-3)*((a-4)^2+5*(a-4)+4)+3*(a-4)^2+13*(a-4)+2 by positivity) using 1
    ring

def P (x y : K) :=
  x^3*(y^2+7*y+10)+x^2*(14*y^2+94*y+126)+x*(63*y^2+399*y+478)+82*y^2+468*y+410

set_option maxHeartbeats 4000000 in
theorem bulk {a r : K} (ha : 5 ≤ a) (hr : 3 ≤ r) :
    F a r (Y (a-1) r) (Y (a+1) (r-1)) ≤ Y a r := by
  have a0 : 0 < a := by linarith
  have a1 : 0 < a-1 := by linarith
  have a2 : 0 < a-2 := by linarith
  have a3 : 0 < a-3 := by linarith
  have r0 : 0 < r := by linarith
  have r1 : 0 < r-1 := by linarith
  have m : 0 < a+2*r-1 := by linarith
  have x : 0 ≤ a-5 := by linarith
  have y : 0 ≤ r-3 := by linarith
  have L : Y (a-1) r = 2*(a+r)/(r*(a-2)*(a-3)) := by unfold Y; ring
  have R : Y (a+1) (r-1) = 2*(a+r+1)/((r-1)*a*(a-1)) := by unfold Y; ring
  have D : 0 < (r-1)*a*(a-1)-2*(a+r+1) := by
    convert (show 0 < (r-3)*((a-5)^2+9*(a-5)+18)+2*(a-5)^2+16*(a-5)+22 by positivity) using 1
    ring
  unfold F alpha beta delta
  rw [L,R,odds _ _ (by positivity), ← sub_nonneg]
  have pos : 0 ≤ 4*P (a-5) (r-3) /
      (r*(a-2)^3*(a-1)*(a+2*r-1)*((r-1)*a*(a-1)-2*(a+r+1))) := by
    unfold P
    exact div_nonneg (by positivity) (by positivity)
  unfold Y
  convert pos using 1
  unfold P
  field_simp
  ring

#print axioms rankTwo
#print axioms yRange
#print axioms bulk
end DyckStep

