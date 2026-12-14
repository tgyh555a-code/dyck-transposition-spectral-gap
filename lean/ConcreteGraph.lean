import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace DyckGraph

def slotCount (a r : ℕ) : ℕ := a + 2 * r - 2

def prefixCount (a j : ℕ) : ℕ := a + 2 * j

/-- The selected slots satisfying all ballot-prefix inequalities. -/
def IsVertex (a r : ℕ) (X : Finset (Fin (slotCount a r))) : Prop :=
  X.card = r ∧
    ∀ j, j < r → (X.filter fun i => i.val < prefixCount a j).card ≥ j + 1

/-- Vertices of `G(a,r)`, represented by their selected slots. -/
def Vertex (a r : ℕ) := {X : Finset (Fin (slotCount a r)) // IsVertex a r X}

/-- Two vertices are adjacent when one selected slot is exchanged with one hole. -/
def Adj {a r : ℕ} (X Y : Vertex a r) : Prop :=
  (X.1 \ Y.1).card = 1 ∧ (Y.1 \ X.1).card = 1

/-- Shift a selected set one position to the right, allowing a cast of the
ambient slot count. -/
def shiftUp {n m : ℕ} (h : n + 1 = m) (X : Finset (Fin n)) :
    Finset (Fin m) :=
  X.image fun i => Fin.cast h i.succ

def zeroSlot (n : ℕ) (hn : 0 < n) : Fin n := ⟨0, hn⟩

/-- Delete slot zero and relabel every remaining slot by its predecessor. -/
def shiftDown {n m : ℕ} (hn : 0 < n) (h : n + 1 = m)
    (X : Finset (Fin m)) : Finset (Fin n) :=
  (X.erase (zeroSlot m (by omega))).image fun i =>
    Fin.predAbove (zeroSlot n hn) (Fin.cast h.symm i)

theorem shiftUp_card {n m : ℕ} (h : n + 1 = m) (X : Finset (Fin n)) :
    (shiftUp h X).card = X.card := by
  unfold shiftUp
  apply Finset.card_image_of_injective
  intro x y hxy
  apply Fin.succ_injective
  exact Fin.cast_injective h hxy

theorem shiftUp_filter {n m : ℕ} (h : n + 1 = m) (X : Finset (Fin n))
    (q : ℕ) :
    (shiftUp h X).filter (fun i => i.val < q + 1) =
      shiftUp h (X.filter (fun i => i.val < q)) := by
  ext y
  simp only [Finset.mem_filter, shiftUp, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, hxy⟩, hy⟩
    refine ⟨x, ⟨hx, ?_⟩, hxy⟩
    have hv : (Fin.cast h x.succ).val = x.val + 1 := by simp
    rw [← hxy] at hy
    omega
  · rintro ⟨x, ⟨hx, hxq⟩, hxy⟩
    refine ⟨⟨x, hx, hxy⟩, ?_⟩
    have hv : (Fin.cast h x.succ).val = x.val + 1 := by simp
    rw [← hxy]
    omega

theorem zero_not_mem_shiftUp {n m : ℕ} (h : n + 1 = m)
    (X : Finset (Fin n)) : zeroSlot m (by omega) ∉ shiftUp h X := by
  intro hz
  rcases Finset.mem_image.mp hz with ⟨i, hi, hEq⟩
  have hv : (Fin.cast h i.succ).val = i.val + 1 := by simp
  have hzval : (Fin.cast h i.succ).val = 0 := by
    have this := congrArg Fin.val hEq
    simp [zeroSlot] at this
  omega

theorem shiftDown_shiftUp {n m : ℕ} (hn : 0 < n) (h : n + 1 = m)
    (X : Finset (Fin n)) : shiftDown hn h (shiftUp h X) = X := by
  subst m
  haveI : NeZero n := ⟨hn.ne'⟩
  unfold shiftDown
  rw [Finset.erase_eq_of_not_mem (zero_not_mem_shiftUp _ _)]
  change (X.image Fin.succ).image (Fin.predAbove 0) = X
  rw [Finset.image_image]
  simp [Function.comp_def, Fin.predAbove_zero_succ]

theorem shiftUp_shiftDown {n m : ℕ} (hn : 0 < n) (h : n + 1 = m)
    (X : Finset (Fin m)) :
    shiftUp h (shiftDown hn h X) = X.erase (zeroSlot m (by omega)) := by
  subst m
  haveI : NeZero n := ⟨hn.ne'⟩
  change ((X.erase 0).image (Fin.predAbove 0)).image Fin.succ = X.erase 0
  rw [Finset.image_image]
  exact Finset.image_congr (g := id)
    (fun _ hi => Fin.succ_predAbove_zero (Finset.mem_erase.mp hi).1) |>.trans
      Finset.image_id

theorem absentSlotCount (a r : ℕ) (ha : 2 ≤ a) (hr : 1 ≤ r) :
    slotCount (a - 1) r + 1 = slotCount a r := by
  unfold slotCount
  omega

theorem presentSlotCount (a r : ℕ) (ha : 2 ≤ a) (hr : 1 ≤ r) :
    slotCount (a + 1) (r - 1) + 1 = slotCount a r := by
  unfold slotCount
  omega

theorem absentLayer_valid {a r : ℕ} (ha : 2 ≤ a)
    (hr : 1 ≤ r) (X : Finset (Fin (slotCount (a - 1) r)))
    (hX : IsVertex (a - 1) r X) :
    IsVertex a r (shiftUp (absentSlotCount a r ha hr) X) := by
  have hsize := absentSlotCount a r ha hr
  constructor
  · rw [shiftUp_card hsize]
    exact hX.1
  · intro j hj
    have hcut : prefixCount a j = prefixCount (a - 1) j + 1 := by
      dsimp [prefixCount]
      omega
    rw [hcut, shiftUp_filter hsize, shiftUp_card hsize]
    exact hX.2 j hj

theorem presentLayer_valid {a r : ℕ} (ha : 2 ≤ a) (hr : 1 ≤ r)
    (X : Finset (Fin (slotCount (a + 1) (r - 1))))
    (hX : IsVertex (a + 1) (r - 1) X) :
    IsVertex a r
      (insert (zeroSlot (slotCount a r) (by dsimp [slotCount]; omega))
        (shiftUp (presentSlotCount a r ha hr) X)) := by
  have hsize := presentSlotCount a r ha hr
  let z : Fin (slotCount a r) := zeroSlot (slotCount a r) (by
    dsimp [slotCount]
    omega)
  change IsVertex a r (insert z (shiftUp hsize X))
  have hzero : z ∉ shiftUp hsize X := by
    exact zero_not_mem_shiftUp hsize X
  constructor
  · rw [Finset.card_insert_of_not_mem hzero, shiftUp_card hsize, hX.1]
    omega
  · intro j hj
    cases j with
    | zero =>
      have hz : z.val < prefixCount a 0 := by simp [prefixCount, z, zeroSlot]; omega
      exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hz⟩⟩
    | succ k =>
      have hcut : prefixCount a (k+1) = prefixCount (a+1) k + 1 := by
        unfold prefixCount
        omega
      have hz : z.val < prefixCount (a+1) k + 1 := Nat.succ_pos _
      rw [hcut, Finset.filter_insert, if_pos hz, shiftUp_filter,
        Finset.card_insert_of_not_mem (zero_not_mem_shiftUp _ _), shiftUp_card]
      exact Nat.succ_le_succ (hX.2 k (by omega))

theorem adj_symm {a r : ℕ} {X Y : Vertex a r} (h : Adj X Y) : Adj Y X :=
  ⟨h.2, h.1⟩

theorem finiteVertex (a r : ℕ) : Finite (Vertex a r) := by
  classical
  letI : Fintype (Finset (Fin (slotCount a r))) := inferInstance
  exact Finite.of_injective Subtype.val (fun x y h => Subtype.ext h)

/-- The leftmost `r` slots. -/
def leftmost (a r : ℕ) (ha : 2 ≤ a) : Finset (Fin (slotCount a r)) :=
  (Finset.univ : Finset (Fin r)).image fun k : Fin r =>
    (⟨k.val, by dsimp [slotCount]; omega⟩ : Fin (slotCount a r))

theorem leftmost_card (a r : ℕ) (ha : 2 ≤ a) :
    (leftmost a r ha).card = r := by
  unfold leftmost
  calc
    ((Finset.univ : Finset (Fin r)).image fun k : Fin r =>
        (⟨k.val, by dsimp [slotCount]; omega⟩ : Fin (slotCount a r))).card =
        (Finset.univ : Finset (Fin r)).card := by
          apply Finset.card_image_of_injective
          intro x y hxy
          exact Fin.ext (by simpa using congrArg Fin.val hxy)
    _ = r := by simp

theorem leftmost_isVertex (a r : ℕ) (ha : 2 ≤ a) :
    IsVertex a r (leftmost a r ha) := by
  constructor
  · exact leftmost_card a r ha
  · intro j hj
    let S : Finset (Fin (slotCount a r)) :=
      (Finset.univ : Finset (Fin (j + 1))).image fun k : Fin (j + 1) =>
        (⟨k.val, by dsimp [slotCount]; omega⟩ : Fin (slotCount a r))
    have hS_card : S.card = j + 1 := by
      dsimp [S]
      calc
        ((Finset.univ : Finset (Fin (j + 1))).image fun k : Fin (j + 1) =>
            (⟨k.val, by dsimp [slotCount]; omega⟩ : Fin (slotCount a r))).card =
            (Finset.univ : Finset (Fin (j + 1))).card := by
              apply Finset.card_image_of_injective
              intro x y hxy
              exact Fin.ext (by simpa using congrArg Fin.val hxy)
        _ = j + 1 := by simp
    have hsub : S ⊆ (leftmost a r ha).filter
        (fun i => i.val < prefixCount a j) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_image.mpr
        refine ⟨⟨k.val, by omega⟩, Finset.mem_univ _, ?_⟩
        rfl
      · dsimp [prefixCount]
        omega
    exact hS_card ▸ Finset.card_le_card hsub

theorem nonemptyVertex (a r : ℕ) (ha : 2 ≤ a) : Nonempty (Vertex a r) :=
  ⟨⟨leftmost a r ha, leftmost_isVertex a r ha⟩⟩

#print axioms adj_symm
#print axioms leftmost_card
#print axioms leftmost_isVertex
#print axioms nonemptyVertex

end DyckGraph
