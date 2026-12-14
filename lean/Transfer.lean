import Coefficients

/-! The full one-slot implication. The inputs from the graph are the
child moments, the parent covariance identity and the pre-completion
energy inequality obtained by the star decomposition. -/
namespace DyckStep
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Bound (a r : ℕ) (J v : K) : Prop :=
  0 ≤ J ∧ v^2 ≤ (C (a:K) (r:K) * weight K a r) * J

set_option maxHeartbeats 2000000

theorem scaleNonneg (a r : ℕ) (ha : 2 ≤ a) (hr : 3 ≤ r) :
    0 ≤ C (a:K) (r:K) * weight K a r := by
  by_cases ha2 : a = 2
  · subst a; simp [weight]
  have hr' : (3:K) ≤ r := by exact_mod_cast hr
  have ha' : (3:K) ≤ a := by exact_mod_cast (show 3 ≤ a by omega)
  refine mul_nonneg (cPos ha' (by linarith : (2:K) ≤ r)).le ?_
  by_cases ha3 : a = 3
  · subst a
    by_cases hr3 : r = 3
    · subst r; norm_num [weight]
    have ran := rightRange (K:=K) 4 (r-1) (by omega) (by omega) (by omega)
    have hz : 0 ≤ fourth K (r-1) ∧ fourth K (r-1) < 1 := by simpa [weight] using ran
    have h1 : 0 < (r:K)-1 := by linarith
    have ht : 0 < 3+2*(r:K)-1 := by linarith
    have hs : 0 < 3+(r:K)-1 := by linarith
    simp only [weight, show (3:ℕ) ≠ 2 by omega, if_false, if_true, hr3, F, mul_zero, zero_add]
    refine add_nonneg ?_ (mul_nonneg ?_ (div_nonneg hz.1 (sub_nonneg.mpr hz.2.le)))
    · unfold beta
      exact div_nonneg (by positivity) (by positivity)
    · unfold delta
      exact div_nonneg (by positivity) (by positivity)
  exact (rightRange (K:=K) a r (by omega) (by omega) (by omega)).1

theorem transfer {a r J x z JA JB d v : K} {l y target : K}
    (ha : 3 ≤ a) (hr : 3 ≤ r)
    (hA : 0 ≤ JA) (hB : 0 ≤ JB)
    (hL : 0 ≤ C (a-1) r * l)
    (hy : 0 ≤ y) (hy' : y < 1) (hF : F a r l y ≤ target)
    (hx : x^2 ≤ C (a-1) r*l*JA)
    (hz : z^2 ≤ C (a+1) (r-1)*y*JB)
    (hv : v = p a r*x + w a r*z + u a r*d)
    (he : s a r*JA + w a r*JB + w a r/H a r*(H a r*d-z)^2
       - (a+r-1)*p a r*w a r*d^2 ≤ J) :
    0 ≤ J ∧ v^2 ≤ C a r*target*J := by
  have a0 : 0 < a := by linarith
  have r0 : 0 < r := by linarith
  have a1 : 0 < a-1 := by linarith
  have r1 : 0 < r-1 := by linarith
  have r2 : 2 ≤ r-1 := by linarith
  have t : 0 < a+r-1 := by linarith
  have g : 0 < a+r-2 := by linarith
  have m : 0 < a+2*r-1 := by linarith
  have H0 : 0 < H a r := div_pos (by positivity) (by positivity)
  have w0 : 0 < w a r := div_pos (by positivity) (by positivity)
  have b0 : 0 < b a r := div_pos (by positivity) (by positivity)
  have p0 : 0 < p a r := div_pos (by positivity) (by positivity)
  have s0 : 0 < s a r := div_pos (mul_pos p0 t) g
  have c0 : 0 < C (a+1) (r-1) := cPos (by linarith) r2
  have cp := DyckCovariance.squareCompletion (a+r-1) (p a r) d z H0.ne' b0.ne'
    (splitMeans ha hr).2.2.2.2.2 (inverseDiff ha hr)
  have e : s a r*JA+w a r*(JB-z^2/C (a+1) (r-1))+
      w a r*b a r*(d-z/b a r)^2 ≤ J := by
    refine le_trans (le_of_eq ?_) he
    calc
      _ = s a r*JA + w a r*JB + w a r*
        (b a r*(d-z/b a r)^2-z^2/C (a+1) (r-1)) := by ring
      _ = _ := by rw [← cp]; ring
  have main := DyckCovariance.propagate (p a r) (u a r) d s0 w0 b0 c0 hL hy hy' hA hB hx hz e
  refine ⟨main.1, ?_⟩
  rw [hv]
  refine main.2.trans (mul_le_mul_of_nonneg_right ?_ main.1)
  have cParent : 0 ≤ C a r := (cPos ha (by linarith : 2 ≤ r)).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hF cParent)
  unfold F
  rw [mul_add, mul_add, ← mul_assoc (C a r) (alpha a r),
      ← mul_assoc (C a r) (delta a r), ← leftCoeff ha hr, ← meanCoeff ha hr,
      ← rightCoeff ha hr]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The arithmetic of the implication for every required pair of natural indices. -/
theorem oneSlot (a r : ℕ) (ha : 3 ≤ a) (hr : 3 ≤ r)
    (h3 : a = 3 → 4 ≤ r) (h4 : a = 4 → 5 ≤ r)
    {J x z JA JB d v : K}
    (hA : Bound (a-1) r JA x) (hB : Bound (a+1) (r-1) JB z)
    (hv : v = p (a:K) r*x + w (a:K) r*z + u (a:K) r*d)
    (he : s (a:K) r*JA + w (a:K) r*JB + w (a:K) r/H (a:K) r*(H (a:K) r*d-z)^2
       - ((a:K)+r-1)*p (a:K) r*w (a:K) r*d^2 ≤ J) :
    Bound a r J v := by
  have ran := allSteps (K:=K) a r ha hr h3 h4
  have nonneg := scaleNonneg (K:=K) (a-1) r (by omega) hr
  have hx := hA.2
  have hz := hB.2
  simp only [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 1 ≤ r by omega),
    Nat.cast_add, Nat.cast_one] at nonneg hx hz
  exact transfer (by exact_mod_cast ha) (by exact_mod_cast hr) hA.1 hB.1 nonneg
    ran.1 ran.2.1 ran.2.2 hx hz hv he

#print axioms transfer
#print axioms oneSlot
end DyckStep

