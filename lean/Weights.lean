import Counting
namespace DyckGraph
open Finset DyckStep
noncomputable section
variable {a r : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem proportions {a r A B : K} (ha : 2 ≤ a) (hr : 1 ≤ r)
    (h : r * A = H a r * B) :
    A = p a r * (A + B) ∧ B = w a r * (A + B) ∧
    p a r * (mu (a-1) r + 1 + r) = mu a r := by
  have h0 : 0 < a := by linarith
  have h1 : 0 < a-1 := by linarith
  have r0 : 0 < r := by linarith
  have m : 0 < a+2*r-1 := by linarith
  have hH : 0 < H a r := div_pos (by positivity) (by positivity)
  have hp : p a r * (r + H a r) = H a r := by
    unfold p H
    field_simp
    ring
  have hw : p a r + w a r = 1 := by
    unfold p w
    field_simp
    ring
  have e : A = p a r * (A + B) := by
    apply mul_right_cancel₀ (show r + H a r ≠ 0 from (add_pos r0 hH).ne')
    calc
      _ = r*A + H a r*A := by ring
      _ = H a r*(A+B) := by rw [h]; ring
      _ = _ := by rw [mul_right_comm (p a r), hp]
  refine ⟨e, ?_, ?_⟩
  · rw [show w a r = 1 - p a r by linarith, sub_mul, ← e]
    ring
  · unfold p mu
    field_simp
    ring

variable (K)
theorem potential_mass (a r : ℕ) (ha : 2 ≤ a) :
    (∑ X : Vertex a r, (potential X : K)) = mu (a:K) r * size K a r := by
  induction r generalizing a with
  | zero =>
    have h0 : (a:K) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    simp only [potential_zero, sum_const, card_univ, nsmul_eq_mul, Nat.cast_sub ha,
      Nat.cast_ofNat, Nat.cast_zero, size, mu]
    field_simp
    ring
  | succ k prev =>
    let r := k+1
    have hr : 1 ≤ r := by omega
    change (∑ X : Vertex a r, (potential X : K)) = mu (a:K) r * size K a r
    induction a using Nat.strong_induction_on with
    | h a left =>
      by_cases ha2 : a = 2
      · subst a; simp [potential_two, mu]
      have ha3 : 3 ≤ a := by omega
      have hb := balance ha hr K
      have hb' : (r:K) * size K (a-1) r = H (a:K) r * size K (a+1) (r-1) := by
        rw [← hb, show r-1 = k from rfl, prev _ (by omega)]
        simp only [Nat.cast_add, Nat.cast_one, H, mu, r]
        ring
      obtain ⟨pA, _, hm⟩ := proportions (by exact_mod_cast ha) (by exact_mod_cast hr) hb'
      rw [sum_layers ha hr, size_layers ha hr]
      simp only [potential_absent ha3 hr, potential_present ha3 hr,
        Nat.cast_add, Nat.cast_one, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [left (a-1) (by omega) (by omega), hb, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
      change mu ((a:K)-1) r * size K (a-1) r + size K (a-1) r +
        r * size K (a-1) r = _
      rw [← hm]
      calc
        _ = (mu ((a:K)-1) r + 1 + r) * size K (a-1) r := by ring
        _ = _ := by conv => lhs; rw [pA]
                    ring

theorem layer_weights (ha : 2 ≤ a) (hr : 1 ≤ r) :
    size K (a-1) r = p (a:K) r * size K a r ∧
    size K (a+1) (r-1) = w (a:K) r * size K a r := by
  have e : (r:K) * size K (a-1) r = H (a:K) r * size K (a+1) (r-1) := by
    rw [← balance ha hr K, potential_mass K _ _ (by omega)]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hr, mu, H]
    ring
  rw [size_layers ha hr]
  obtain ⟨hA, hB, _⟩ := proportions (by exact_mod_cast ha) (by exact_mod_cast hr) e
  exact ⟨hA, hB⟩

#print axioms potential_mass
#print axioms layer_weights
end
end DyckGraph
