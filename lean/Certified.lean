import Laplacian
namespace DyckGraph
open Finset DyckStep
noncomputable section
variable {a r : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem form_eq (l : List (Vertex a r)) (hn : l.Nodup) (hc : l.toFinset = univ)
    (ha : 2 ≤ a) (m d : ℤ) (f : Vertex a r → K) :
    form univ (matrix l m d) f = (size K a r)^2 *
      ((m:K)*defect f - (d:K)*(a:K)^2*(covariance f)^2) := by
  have h (X : Vertex a r) :
      (∑ Z, (matrix l m d X Z:K) * f X * f Z) =
      (∑ Z, (matrix l m d X Z:K) * f Z) * f X := by
    rw [sum_mul]
    exact sum_congr rfl fun Z _ => by ring
  have he : form univ (matrix l m d) f =
      (m:K) * (size K a r * (rawEnergy f - ((a:K)+r-1)*squares f) +
        ((a:K)+r-1)*(∑ Z, f Z)^2) - (d:K)*(∑ Z, (signal Z:K)*f Z)^2 := by
    simp only [form, h, matrix_row l hn hc]
    rw [raw_lap, squares, sq (∑ Z, f Z), sq (∑ Z, (signal Z:K)*f Z)]
    simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, mul_assoc, ← mul_sum, ← sq]
    have ez : (∑ X, (signal X:K)*((∑ Z, (signal Z:K)*f Z)*f X)) =
        (∑ Z, (signal Z:K)*f Z)^2 := by
      rw [sq, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    rw [ez]
  rw [he, signal_sum f ha, squares_eq ha f, sum_avg ha f, raw_eq ha f, defect]
  ring

theorem certified (l : List (Vertex a r)) (hn : l.Nodup) (hc : l.toFinset = univ)
    (ha : 2 ≤ a) (m d : ℤ) (hd : 0 < d)
    (hk : (m:K) = (d:K)*(a:K)^2*(C (a:K) r*weight K a r))
    (hp : 0 < C (a:K) r*weight K a r)
    (hs : schur (matrix l m d) 1 l = true) : Estimate K a r := by
  intro f
  have h := schur_sound l (matrix l m d) 1 f (by decide) hn hs
  rw [hc, form_eq l hn hc ha, hk, mul_assoc ((d:K)*(a:K)^2), ← mul_sub] at h
  have h0 := size_pos ha K r
  have ha0 : (0:K) < a := by exact_mod_cast (show 0 < a by omega)
  have hd0 : (0:K) < d := by exact_mod_cast hd
  have hh := sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right h (pow_pos h0 _)) (mul_pos hd0 (pow_pos ha0 _)))
  exact ⟨nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hh) hp, hh⟩

#print axioms form_eq
#print axioms certified
end
end DyckGraph
