import AllSteps

/-! Coefficients of the one-slot splitting formula. -/
namespace DyckStep
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def C (a r : K) := (a-2)^2*(a+r)*r/(a^2*(a+r-1))
def mu (a r : K) := (a-2)*(a+r)/a
def H (a r : K) := (a-1)*(a+r)/(a+1)
def p (a r : K) := (a-1)*(a+r)/(a*(a+2*r-1))
def w (a r : K) := r*(a+1)/(a*(a+2*r-1))
def b (a r : K) := (a-1)^2*(a+r)*(r-1)/(a*(a+1)*(a+2*r-1))
def u (a r : K) := -2*r*(a+r)/(a^2*(a+2*r-1))
def s (a r : K) := p a r * (a+r-1) / (a+r-2)

set_option maxHeartbeats 2800000

theorem splitMeans {a r : K} (ha : 3 ≤ a) (hr : 3 ≤ r) :
    H a r = mu (a+1) (r-1) ∧
    p a r + w a r = 1 ∧ p a r*r = w a r*H a r ∧
    p a r*(mu (a-1) r+1)+w a r*H a r = mu a r ∧
    u a r = p a r * w a r * (mu (a-1) r + 1 - H a r) ∧
    b a r = H a r - (a+r-1)*p a r := by
  have a0 : 0 < a := by linarith
  have a1 : 0 < a-1 := by linarith
  have m : 0 < a+2*r-1 := by linarith
  unfold H mu p w u b
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem cPos {a r : K} (ha : 3 ≤ a) (hr : 2 ≤ r) : 0 < C a r := by
  have a0 : 0 < a := by linarith
  have r0 : 0 < r := by linarith
  have a2 : 0 < a-2 := by linarith
  have t : 0 < a+r-1 := by linarith
  exact div_pos (by positivity) (by positivity)

/-- Identity converting the negative covariance term to the right-child scale. -/
theorem inverseDiff {a r : K} (ha : 3 ≤ a) (hr : 3 ≤ r) :
    1/b a r - 1/H a r = 1/C (a+1) (r-1) := by
  have a0 : 0 < a := by linarith
  have r0 : 0 < r := by linarith
  have a1 : 0 < a-1 := by linarith
  have r1 : 0 < r-1 := by linarith
  unfold H C b
  rw [show a+1-2=a-1 by ring, show a+1+(r-1)=a+r by ring]
  field_simp
  ring

theorem leftCoeff {a r : K} (ha : 3 ≤ a) (hr : 3 ≤ r) :
    p a r ^ 2 * C (a-1) r / s a r = C a r * alpha a r := by
  have a0 : 0 < a := by linarith
  have r0 : 0 < r := by linarith
  have a1 : 0 < a-1 := by linarith
  have a2 : 0 < a-2 := by linarith
  have t : 0 < a+r-1 := by linarith
  have g : 0 < a+r-2 := by linarith
  have m : 0 < a+2*r-1 := by linarith
  unfold C s p alpha
  rw [show a-1+r=a+r-1 by ring, show a+r-1-1 = a+r-2 by ring]
  field_simp
  ring

theorem meanCoeff {a r : K} (ha : 3 ≤ a) (hr : 3 ≤ r) :
    u a r ^ 2 / (w a r*b a r) = C a r * beta a r := by
  have a0 : 0 < a := by linarith
  have r0 : 0 < r := by linarith
  have a1 : 0 < a-1 := by linarith
  have a2 : 0 < a-2 := by linarith
  have r1 : 0 < r-1 := by linarith
  have t : 0 < a+r-1 := by linarith
  have m : 0 < a+2*r-1 := by linarith
  unfold u w b C beta
  field_simp
  ring

theorem rightCoeff {a r : K} (ha : 3 ≤ a) (hr : 3 ≤ r) :
    (w a r + u a r / b a r)^2 * C (a+1) (r-1) / w a r = C a r * delta a r := by
  have a0 : 0 < a := by linarith
  have r0 : 0 < r := by linarith
  have a1 : 0 < a-1 := by linarith
  have a2 : 0 < a-2 := by linarith
  have r1 : 0 < r-1 := by linarith
  have t : 0 < a+r-1 := by linarith
  have m : 0 < a+2*r-1 := by linarith
  have red : w a r + u a r / b a r =
      r*(a+1)^2*(a*r-a-3*r+1)/(a*(a-1)^2*(r-1)*(a+2*r-1)) := by
    unfold w u b
    field_simp
    ring
  rw [red]
  unfold C delta w
  rw [show a+1-2=a-1 by ring, show a+1+(r-1)=a+r by ring]
  field_simp
  ring

#print axioms splitMeans
#print axioms inverseDiff
#print axioms leftCoeff
#print axioms meanCoeff
#print axioms rightCoeff
end DyckStep

