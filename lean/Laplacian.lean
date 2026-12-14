import FiniteData
namespace DyckGraph
open Finset DyckStep
noncomputable section
open scoped Classical
variable {a r : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def lap (f : Vertex a r → K) (X : Vertex a r) :=
  ∑ Z, (arc X Z:K) * (f X - f Z)

theorem arc_symm (X Z : Vertex a r) : arc X Z = arc Z X := by
  simp only [arc, card_sdiff_comm (X.2.1.trans Z.2.1.symm)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem arc_energy (f : Vertex a r → K) (X Z : Vertex a r) :
    edge f X Z = (arc X Z:K)*(f X-f Z)^2 := by
  simp only [edge, adj_iff_diff, arc]
  split <;> simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem lap_symm (f g : Vertex a r → K) :
    (∑ X, lap f X * g X) = ∑ X, lap g X * f X := by
  have e (u v : Vertex a r → K) :
      (∑ X, lap u X * v X) =
      (∑ X, ∑ Z, (arc X Z:K)*u X*v X) - ∑ X, ∑ Z, (arc X Z:K)*u Z*v X := by
    simp only [lap, sum_mul, mul_sub, sub_mul, sum_sub_distrib]
  rw [e, e]
  congr 1
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun X _ => sum_congr rfl fun Z _ => by rw [arc_symm X Z]; ring

theorem raw_lap (f : Vertex a r → K) : rawEnergy f = ∑ X, lap f X * f X := by
  have he (X Z) : edge f X Z =
      (arc X Z:K)*(f X-f Z)*f X + (arc Z X:K)*(f Z-f X)*f Z := by
    rw [arc_energy, arc_symm Z X]; ring
  unfold rawEnergy
  simp only [he, sum_add_distrib, lap, sum_mul]
  rw [sum_comm (f := fun X Z => (arc Z X:K)*(f Z-f X)*f Z)]
  ring

theorem signal_sum (f : Vertex a r → K) (ha : 2 ≤ a) :
    (∑ X, (signal X:K) * f X) = (a:K)*size K a r * covariance f := by
  have h0 : (a:K) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  simp only [signal, height_eq, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  rw [covariance, avg, avg]
  have h1 := (size_pos ha K r).ne'
  unfold mu
  field_simp
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem list_sum (l : List (Vertex a r)) (hn : l.Nodup) (hc : l.toFinset = univ)
    (f : Vertex a r → ℤ) : ((l.map f).sum:K) = ∑ X, (f X:K) := by
  rw [← hc]
  clear hc
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, List.sum_cons, Int.cast_add, ih hl, List.toFinset_cons,
      sum_insert (show i ∉ l.toFinset by simpa)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem matrix_row (l : List (Vertex a r)) (hn : l.Nodup) (hc : l.toFinset = univ)
    (m d : ℤ) (f : Vertex a r → K) (X : Vertex a r) :
    (∑ Z, (matrix l m d X Z:K) * f Z) =
    (m:K) * (size K a r * (lap f X - ((a:K)+r-1)*f X) + ((a:K)+r-1)*(∑ Z, f Z)) -
      d * (signal X:K) * ∑ Z, (signal Z:K) * f Z := by
  have hc' : (l.length:K) = size K a r := by
    rw [← List.toFinset_card_of_nodup hn, hc, card_univ]; rfl
  have hd : (∑ Z, ((if X = Z then (l.map (arc X)).sum - ((a:ℤ)+r-1) else 0 : ℤ):K)*f Z) =
      ((∑ Z, (arc X Z:K)) - ((a:K)+r-1))*f X := by
    rw [sum_eq_single X]
    · rw [if_pos rfl, Int.cast_sub, list_sum l hn hc]
      push_cast; rfl
    · intro Z _ h; simp [Ne.symm h]
    · simp
  simp only [matrix, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
    hc', sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, mul_assoc, ← mul_sum]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one] at hd
  rw [hd]
  simp only [lap, mul_sub, sum_sub_distrib, ← sum_mul]
  ring

#print axioms raw_lap
#print axioms matrix_row
end
end DyckGraph
