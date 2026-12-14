import Transfer
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DyckStep
open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
set_option maxHeartbeats 1600000

variable {α : Type}

def clique (S : Finset α) (f : α → K) : K :=
  (∑ i ∈ S, ∑ j ∈ S, (f i - f j)^2)/2

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem starIdentity (S : Finset α) (f : α → K) (h2 : (2:K) ≠ 0) :
    clique S f = (S.card:K)*(∑ i ∈ S, f i^2) - (∑ i ∈ S, f i)^2 := by
  unfold clique
  rw [div_eq_iff h2]
  simp only [sub_sq, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_const, nsmul_eq_mul, ← sum_mul]
  ring

theorem starBound (S : Finset α) (f : α → K) (t m : K)
    (hm : 0 < m) (hb : (S.card:K) ≤ m) :
    clique S f / m + 2*t*(∑ i ∈ S, f i) - t^2*(S.card:K) ≤ ∑ i ∈ S, f i^2 := by
  have hn : 0 ≤ ∑ i ∈ S, (f i-t)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hgt := mul_nonneg (sub_nonneg.mpr hb) hn
  have hsum : (∑ i ∈ S, (f i-t)^2) =
      (∑ i ∈ S, f i^2) - 2*(∑ i ∈ S, f i)*t + (S.card:K)*t^2 := by
    simp only [sub_sq, sum_sub_distrib, sum_add_distrib, sum_const,
      nsmul_eq_mul, ← sum_mul, ← mul_sum]
  rw [hsum] at hgt
  rw [starIdentity S f (by norm_num), sub_le_iff_le_add,
    ← le_sub_iff_add_le, div_le_iff₀ hm]
  nlinarith only [hgt, sq_nonneg ((∑ i ∈ S, f i) - (S.card:K)*t)]

/-- A finite family of stars. The entry v i j is leaf minus center.
The positive normalization is a common multiplier for all sums. -/
structure Stars (K : Type*) where
  Center : Type
  Leaf : Type
  centers : Finset Center
  leaves : Center → Finset Leaf
  v : Center → Leaf → K
  norm : K

namespace Stars
variable (D : Stars K)
def valid (m : K) := 0 ≤ D.norm ∧ ∀ i ∈ D.centers, ((D.leaves i).card:K) ≤ m
def mesh := D.norm * ∑ i ∈ D.centers, clique (D.leaves i) (D.v i)
def total := D.norm * ∑ i ∈ D.centers, ∑ j ∈ D.leaves i, (D.v i j)^2
def first := D.norm * ∑ i ∈ D.centers, ∑ j ∈ D.leaves i, D.v i j
def mass := D.norm * ∑ i ∈ D.centers, ((D.leaves i).card:K)

theorem bound (t m : K) (hm : 0 < m) (ok : D.valid m) :
    D.mesh/m + 2*t*D.first - t^2*D.mass ≤ D.total := by
  have hl := Finset.sum_le_sum (s := D.centers)
    (fun i hi => starBound (D.leaves i) (D.v i) t m hm (ok.2 i hi))
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, div_eq_mul_inv, ← sum_mul] at hl
  unfold mesh first mass total
  convert mul_le_mul_of_nonneg_left hl ok.1 using 1
  ring

theorem basic (m : K) (hm : 0 < m) (ok : D.valid m) :
    D.mesh/m ≤ D.total := by simpa using D.bound 0 m hm ok

theorem centered (m H w q : K) (hm : 0 < m) (hH : 0 < H) (ok : D.valid m)
    (hi : D.first = w*q) (hc : D.mass = w*H) :
    D.mesh/m + w/H*q^2 ≤ D.total := by
  have h := D.bound (q/H) m hm ok
  rw [hi,hc] at h
  convert h using 1
  field_simp
  ring

end Stars
#print axioms starIdentity
#print axioms Stars.centered
end DyckStep
