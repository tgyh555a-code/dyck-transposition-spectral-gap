import SmallRanks
import Resolvent
import Data44

namespace DyckGraph
open Finset DyckStep
noncomputable section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def solution44 (X : Vertex 4 4) : K := (g44 X:K)/(denominator44:K)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mean44 : (∑ X, (solution44 X:K)) = 0 := by
  have h := list_sum (K:=K) vs44 nodup_44 complete_44 g44
  rw [centered44, Int.cast_zero] at h
  simp only [solution44, div_eq_mul_inv, ← sum_mul, ← h, zero_mul]

theorem cov44 : covariance (solution44 (K:=K)) =
    (149976404715739068035272:K) / (1418044349153286942360 * 165) := by
  have h := list_sum (K:=K) vs44 nodup_44 complete_44 (fun X => (heightN X:ℤ)*g44 X)
  rw [total44] at h
  simp only [height_eq, Int.cast_mul, Int.cast_natCast] at h
  have he : Fintype.card (Vertex 4 4) = 165 := by
    have hc := count_44
    unfold size at hc
    exact_mod_cast hc
  rw [covariance, avg, avg, mean44, zero_div, mul_zero, sub_zero]
  simp only [solution44, div_eq_mul_inv, ← mul_assoc, ← sum_mul, ← h, size, he, denominator44]
  norm_num

theorem solved44 (X : Vertex 4 4) :
    shiftedLap (solution44 (K:=K)) X = (potential X:K) - mu (4:K) 4 := by
  have hx : X ∈ vs44 := List.mem_toFinset.mp (by rw [complete_44]; exact mem_univ _)
  have hh := List.all_eq_true.mp equation44 X hx
  rw [check44, beq_iff_eq] at hh
  have h := congrArg (fun n : ℤ => (n:K)) hh
  dsimp only at h
  rw [Int.cast_sub, list_sum vs44 nodup_44 complete_44, height_eq] at h
  push_cast at h
  have hn : (denominator44:K) ≠ 0 := by norm_num [denominator44]
  rw [shiftedLap, lap]
  have e (Y : Vertex 4 4) : (arc X Y:K) * (solution44 X - solution44 Y) =
      (arc X Y:K) * ((g44 X:K) - g44 Y) * (denominator44:K)⁻¹ := by
    unfold solution44
    ring
  simp only [e, ← sum_mul, solution44, mu]
  norm_num
  field_simp
  rw [sum_mul]
  simp only [div_mul_cancel₀ _ hn]
  linarith only [h]

theorem estimate44 : Estimate K 4 4 := by
  apply poisson_bound (by decide) poincare44 solution44 _ mean44
  · rw [cov44]; norm_num
  · rw [cov44]; norm_num [C, weight, fourth]
  · intro X
    simpa using (solved44 (K:=K) X)

theorem poincare (a r : ℕ) (ha : 2 ≤ a) (hr : 1 ≤ r) : Poincare K a r :=
  of_three_estimates estimate33 estimate43 estimate44 a r ha hr

theorem graph_lower {a r : ℕ} (ha : 2 ≤ a) (hr : 1 ≤ r) (f : Vertex a r → K) :
    ((a:K)+r-1)*variance f ≤ energy f := poincare a r ha hr f

#print axioms solved44
#print axioms estimate44
#print axioms graph_lower
end
end DyckGraph
