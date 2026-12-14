import Schur
namespace DyckGraph
open Finset DyckStep
variable {a r : ℕ}

def validSet (a r : ℕ) (S : Finset (Fin (slotCount a r))) : Bool :=
  decide (S.card = r) && (List.range r).all fun j =>
    decide (j+1 ≤ (S.filter fun k => k.val < prefixCount a j).card)

theorem valid_iff (S : Finset (Fin (slotCount a r))) : validSet a r S = true ↔ IsVertex a r S := by
  simp only [validSet, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  rfl

def checked (ha : 2 ≤ a) (S : Finset (Fin (slotCount a r))) : Vertex a r :=
  if h : validSet a r S then ⟨S,(valid_iff S).mp h⟩ else
    ⟨_, leftmost_isVertex a r ha⟩

instance decV (a r : ℕ) : DecidableEq (Vertex a r) :=
  fun X Y => decidable_of_iff (X.val = Y.val) Subtype.ext_iff.symm

def heightN (X : Vertex a r) :=
  (univ.filter fun i : Fin (slotCount a r) => i ∉ X.1 ∧
    (List.range (r+1)).all (fun j => decide (j+1 ≤
      ((insert i X.1).filter fun k => k.val < prefixCount (a-2) j).card)) = true).card

theorem height_eq (X : Vertex a r) : heightN X = potential X := by
  unfold heightN potential
  congr 1
  ext i
  simp only [mem_openings, mem_filter, mem_univ, true_and, List.all_eq_true, List.mem_range,
    decide_eq_true_eq]

def arc (X Z : Vertex a r) : ℤ := if (X.val \ Z.val).card = 1 then 1 else 0

def signal (X : Vertex a r) : ℤ := (a:ℤ)*heightN X - ((a:ℤ)-2)*(a+r)

def matrix (l : List (Vertex a r)) (m d : ℤ) (X Z : Vertex a r) : ℤ :=
  let τ := (a:ℤ)+r-1
  let D := if X = Z then (l.map (arc X)).sum - τ else 0
  m * ((l.length:ℤ) * (D - arc X Z) + τ) - d * signal X * signal Z

theorem enumeration (l : List (Vertex a r)) (hn : l.Nodup)
    (hc : size ℚ a r = l.length) : l.toFinset = univ := by
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ, List.toFinset_card_of_nodup hn]
  unfold size at hc
  exact le_of_eq (by exact_mod_cast hc)

theorem count_from_child (ha : 2 ≤ a) (hr : 1 ≤ r) :
    size ℚ (a+1) (r-1) = w (a:ℚ) r * size ℚ a r := (layer_weights ℚ ha hr).2

theorem count_33 : size ℚ 3 3 = 28 := by
  have h := count_from_child (a:=3) (r:=3) (by decide) (by decide)
  have hh := size_pair (K:=ℚ) (a:=4) (by decide)
  norm_num [w] at h hh
  linarith

theorem count_43 : size ℚ 4 3 = 48 := by
  have h := count_from_child (a:=4) (r:=3) (by decide) (by decide)
  have hh := size_pair (K:=ℚ) (a:=5) (by decide)
  norm_num [w] at h hh
  linarith

theorem count_44 : size ℚ 4 4 = 165 := by
  have h := count_from_child (a:=4) (r:=4) (by decide) (by decide)
  have h' := count_from_child (a:=5) (r:=3) (by decide) (by decide)
  have hh := size_pair (K:=ℚ) (a:=6) (by decide)
  norm_num [w] at h h' hh
  linarith

#print axioms height_eq
#print axioms enumeration
#print axioms count_44
end DyckGraph
