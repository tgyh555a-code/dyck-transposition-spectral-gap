import GraphTheorem
namespace DyckGraph
open Finset
variable {α : Type} [DecidableEq α] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def minorStep (M : α → α → ℤ) (i x y : α) := M i i * M x y - M x i * M i y

/-- Each positive pivot uses the previous pivot as an exact divisor.
The residual block must vanish when the first nonpositive pivot is reached. -/
def schur (M : α → α → ℤ) (d : ℤ) : List α → Bool
  | [] => true
  | i::l =>
    let p := M i i
    let R := minorStep M i
    if 0 < p then
      l.all (fun x => M x i == M i x && l.all (fun y => R x y / d * d == R x y)) &&
      schur (fun x y => R x y / d) p l
    else (i::l).all fun x => (i::l).all fun y => M x y == 0

def form (S : Finset α) (M : α → α → ℤ) (f : α → K) :=
  ∑ x ∈ S, ∑ y ∈ S, (M x y : K)*f x*f y

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem schur_identity (S : Finset α) (M : α → α → ℤ) (f : α → K) (i : α)
    (hi : i ∉ S) (hs : ∀ x ∈ S, M x i = M i x) :
    (M i i:K) * form (insert i S) M f =
      ((M i i:K)*f i + ∑ x ∈ S, (M i x:K)*f x)^2 + form S (minorStep M i) f := by
  have e : form (insert i S) M f =
      (M i i:K)*f i^2 + 2*f i*(∑ x ∈ S, (M i x:K)*f x) + form S M f := by
    simp only [form, sum_insert hi, sum_add_distrib]
    rw [← add_assoc, add_assoc (_ * _ * _)]
    congr 1
    rw [mul_assoc, ← sq, ← sum_add_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro x hx
    rw [hs x hx]
    ring
  have he : form S (minorStep M i) f =
      (M i i:K)*form S M f - (∑ x ∈ S, (M i x:K)*f x)^2 := by
    rw [sq]
    simp only [form, mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    rw [minorStep, hs x hx]
    push_cast
    ring
  rw [e, he]
  ring

theorem schur_sound (l : List α) (M : α → α → ℤ) (d : ℤ) (f : α → K)
    (hd : 0 < d) (hl : l.Nodup) (h : schur M d l = true) :
    0 ≤ form l.toFinset M f := by
  induction l generalizing M d with
  | nil => simp [form]
  | cons i l ih =>
    rw [schur] at h
    split at h
    next hp =>
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
      obtain ⟨he,ht⟩ := h
      have h0 := ih _ _ hp (List.nodup_cons.mp hl).2 ht
      let S := l.toFinset
      have hs : ∀ x ∈ S, M x i = M i x := fun x hx => (he x (List.mem_toFinset.mp hx)).1
      have hi : i ∉ S := by simpa [S] using (List.nodup_cons.mp hl).1
      have hm : form S (minorStep M i) f =
          (d:K) * form S (fun x y => minorStep M i x y / d) f := by
        simp only [form, mul_sum]
        refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
        have heq : ((minorStep M i x y / d:ℤ):K) * (d:K) = (minorStep M i x y:K) := by
          exact_mod_cast (he x (List.mem_toFinset.mp hx)).2 y (List.mem_toFinset.mp hy)
        rw [← heq]
        ring
      rw [List.toFinset_cons]
      apply nonneg_of_mul_nonneg_right _ (show (0:K) < (M i i:K) by exact_mod_cast hp)
      rw [schur_identity S M f i hi hs, hm]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by exact_mod_cast hd.le) h0)
    next hp =>
      simp only [List.all_eq_true, beq_iff_eq] at h
      refine sum_nonneg fun x hx => sum_nonneg fun y hy => ?_
      rw [h x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)]
      simp

#print axioms schur_sound
end DyckGraph
