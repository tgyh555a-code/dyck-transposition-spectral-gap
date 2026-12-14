import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Scalar part of Section 3. The graph inequalities and the choice of
parameters are separate inputs. The field may be any linearly ordered field.
-/
namespace DyckCovariance
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem addBound {x y a b e f : K}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hx : x^2 ≤ a * e) (hy : y^2 ≤ b * f) :
    (x+y)^2 ≤ (a+b)*(e+f) := by
  have hprod : x^2 * y^2 ≤ (a*e)*(b*f) :=
    mul_le_mul hx hy (sq_nonneg _) (mul_nonneg ha he)
  have hsq : (2*x*y)^2 ≤ (a*f+b*e)^2 := by
    nlinarith only [hprod, sq_nonneg (a*f-b*e)]
  have hn := add_nonneg (mul_nonneg ha hf) (mul_nonneg hb he)
  have hc : 2*x*y ≤ a*f+b*e := by
    by_contra! bad
    exact (not_lt_of_ge hsq) (by
      nlinarith only [mul_pos (sub_pos.mpr bad) (add_pos_of_pos_of_nonneg
        (lt_of_le_of_lt hn bad) hn)])
  nlinarith only [hc,hx,hy]

theorem scaledBound {x e a : K} (c : K) {s : K} (hs : 0 < s)
    (hx : x^2 ≤ a * e) :
    (c*x)^2 ≤ (c^2*a/s)*(s*e) := by
  calc
    _ = c^2*x^2 := mul_pow _ _ _
    _ ≤ c^2*(a*e) := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    _ = _ := by field_simp; ring

theorem squareCompletion {H b C : K} (t p d z : K)
    (hH : H ≠ 0) (hb : b ≠ 0)
    (hdef : b = H - t*p) (hid : 1/b - 1/H = 1/C) :
    (H*d-z)^2/H - t*p*d^2 = b*(d-z/b)^2-z^2/C := by
  have hid' : z^2/C = z^2*(1/b-1/H) := by rw [hid]; ring
  rw [hid']
  have htp : t*p = H-b := by rw [hdef]; ring
  rw [htp]
  field_simp
  ring

-- The weights s,w,b correspond to p*t/(t-1), Pr(B), and H-t*p.
-- R = C_A*y_A, C = C_B, y = y_B. J is bounded from below by (7).
theorem propagate {s w b R C y JA JB J x z : K} (p u d : K)
    (hs : 0 < s) (hw : 0 < w) (hb : 0 < b) (hC : 0 < C)
    (hR : 0 ≤ R) (hy : 0 ≤ y) (h1 : y < 1)
    (hA : 0 ≤ JA) (hB : 0 ≤ JB)
    (hx : x^2 ≤ R*JA) (hz : z^2 ≤ (C*y)*JB)
    (hJ : s*JA + w*(JB-z^2/C) + w*b*(d-z/b)^2 ≤ J) :
    0 ≤ J ∧
    (p*x+w*z+u*d)^2 ≤
      (p^2*R/s + (w+u/b)^2*(C*y)/(w*(1-y)) + u^2/(w*b)) * J := by
  have hw' := mul_pos hw (sub_pos.mpr h1)
  have hwb := mul_pos hw hb
  have hz' : z^2/C ≤ y*JB := (div_le_iff₀ hC).mpr (by
    calc z^2 ≤ (C*y)*JB := hz
         _ = y*JB*C := by ring)
  have hJ' : s*JA+w*(1-y)*JB+w*b*(d-z/b)^2 ≤ J := by
    refine le_trans ?_ hJ
    have hh := mul_le_mul_of_nonneg_left hz' hw.le
    linarith only [hh]
  have e1 := mul_nonneg hs.le hA
  have e2 := mul_nonneg hw'.le hB
  have e3 := mul_nonneg hwb.le (sq_nonneg (d-z/b))
  have a1 := div_nonneg (mul_nonneg (sq_nonneg p) hR) hs.le
  have a2 := div_nonneg (mul_nonneg (sq_nonneg (w+u/b)) (mul_nonneg hC.le hy)) hw'.le
  have a3 := div_nonneg (sq_nonneg u) hwb.le
  have h12 := addBound a1 a2 e1 e2 (scaledBound p hs hx) (scaledBound (w+u/b) hw' hz)
  have h3 : (u*(d-z/b))^2 ≤ (u^2/(w*b))*(w*b*(d-z/b)^2) := by
    apply le_of_eq
    rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ hwb.ne']
  have hall := addBound (add_nonneg a1 a2) a3 (add_nonneg e1 e2) e3 h12 h3
  refine ⟨le_trans (add_nonneg (add_nonneg e1 e2) e3) hJ', ?_⟩
  have heq : p*x+w*z+u*d = p*x+(w+u/b)*z+u*(d-z/b) := by
    field_simp
    ring
  rw [heq]
  exact hall.trans (mul_le_mul_of_nonneg_left hJ' (add_nonneg (add_nonneg a1 a2) a3))

#print axioms squareCompletion
#print axioms propagate
end DyckCovariance

