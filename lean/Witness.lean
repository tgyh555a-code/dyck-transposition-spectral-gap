import Cells
namespace DyckGraph
open Finset DyckStep
noncomputable section
open scoped Classical
variable {a : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def coeff (X : Vertex a 2) : K :=
  (∑ i ∈ X.1, ((fiber i).card:K)) - ((a:K)+1)

def residual (f : Vertex a 2 → K) (X : Vertex a 2) :=
  coeff X * f X - liftRow (rows f) X

def Cells.shifted (M : Cells K) (x : K) : Cells K where
  ot := x*M.ot - (M.rowO x + M.rowT x)
  st := x*M.st - (M.rowS x + M.rowT x)
  oo := (x+1)*M.oo - (M.rowO x + M.rowO x)
  os := (x+1)*M.os - (M.rowO x + M.rowS x)
  ss := (x+1)*M.ss - (M.rowS x + M.rowS x)

def heights (x : K) : Cells K := ⟨x-1, x-2, x, x, x-2⟩
def Cells.minus (M : Cells K) (b : K) : Cells K :=
  ⟨M.ot-b,M.st-b,M.oo-b,M.os-b,M.ss-b⟩
def Cells.prod (M N : Cells K) : Cells K :=
  ⟨M.ot*N.ot, M.st*N.st, M.oo*N.oo, M.os*N.os, M.ss*N.ss⟩

omit [IsStrictOrderedRing K] in
theorem height_entry (ha : 2 ≤ a) (i j : Point a) (h : j ∈ partners i) :
    (potential (pair i j h):K) = entry (heights (a:K)) i j := by
  have e (x y : Point a) (hx : x.val < a) (hy : y ∈ partners x) :
      (potential (pair x y hy):K) = entry (heights (a:K)) x y := by
    rw [potential_pair ha x y hx hy]
    unfold entry pick heights
    split_ifs <;> first | omega | simp [Nat.cast_sub ha, Nat.cast_sub (by omega : 1 ≤ a)]
  rcases ((partners_mem i j).mp h).2 with hi|hj
  · exact e i j hi h
  have h' := (partners_mem j i).mpr ⟨((partners_mem i j).mp h).1.symm, Or.inl hj⟩
  rw [show pair i j h = pair j i h' from Subtype.ext (pair_comm _ _), entry_comm]
  exact e j i hj h'

theorem residual_entry (ha : 2 ≤ a) (M : Cells K) (X : Vertex a 2) :
    residual (tableFn M) X = tableFn (M.shifted a) X := by
  obtain ⟨i,j,hi,hj,rfl⟩ := pair_cases X
  have hn := ((partners_mem i j).mp hj).1
  rw [residual, table_pair, table_pair, liftRow, coeff]
  have h := row_formula ha (tableFn M) M (table_pair M)
  simp only [pair, sum_insert (show i ∉ ({j} : Finset _) by simp [hn]), sum_singleton,
    fiber_card, h, entry, pick, Cells.shifted, if_pos hi]
  split_ifs <;> first | omega | (push_cast; ring)

def witness (x : K) : Cells K where
  ot := -(x^2-4*x-16)/(2*x*(x-2))
  st := -(x+8)/(2*x)
  oo := 2*(x^2+6*x+4)/(x*(x-2)*(x+1))
  os := -2*(x^2-5*x-4)/(x*(x-2)*(x+1))
  ss := -4*(2*x+1)/(x*(x+1))

set_option maxHeartbeats 2500000 in
theorem witness_id {x : K} (hx : 5 ≤ x) :
    (witness x).shifted x = (heights x).minus (mu x 2) ∧
    (witness x).total x = 0 ∧
    ((heights x).prod (witness x)).total x = x*(x+3)*(C x 2*rankRatio x) := by
  have h : 0 < x := by linarith
  have h2 : 0 < x-2 := by linarith
  have he : x+2-1 = x+1 := by ring
  simp only [Cells.shifted, Cells.total, Cells.prod, Cells.minus, Cells.rowO, Cells.rowS,
    Cells.rowT, heights, witness, mu, C, rankRatio, he, Cells.mk.injEq]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> field_simp <;> ring

omit [IsStrictOrderedRing K] in
theorem size_pair (ha : 2 ≤ a) : 2 * size K a 2 = (a:K)*(a+3) := by
  let U : Cells K := ⟨1,1,1,1,1⟩
  have hh (i j : Point a) (h : j ∈ partners i) : (1:K) = entry U i j := by
    have := ((partners_mem i j).mp h).2
    unfold entry pick
    split_ifs <;> first | rfl | omega
  have ht := table_total ha (fun _ => (1:K)) U hh
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at ht
  unfold size
  rw [ht]
  simp only [Cells.total, Cells.rowO, Cells.rowS, Cells.rowT, U]
  ring

theorem witness_spec (ha : 5 ≤ a) :
    let g : Vertex a 2 → K := tableFn (witness (a:K))
    (∀ X, residual g X = (potential X:K) - mu (a:K) 2) ∧
      (∑ X, g X) = 0 ∧ covariance g = C (a:K) 2 * rankRatio (a:K) := by
  have h : 2 ≤ a := by omega
  have hn := size_pos h K 2
  obtain ⟨h1,h2,h3⟩ := witness_id (by exact_mod_cast ha : (5:K) ≤ a)
  let M := witness (a:K)
  let g : Vertex a 2 → K := tableFn M
  have h0 : (∑ X, g X) = 0 := by
    have he := table_total h g M (table_pair M)
    unfold M at he
    rw [h2] at he
    linarith
  refine ⟨?_,h0,?_⟩
  · intro X
    obtain ⟨i,j,hi,hj,rfl⟩ := pair_cases X
    rw [residual_entry h, h1, table_pair, height_entry h]
    unfold entry pick Cells.minus
    split_ifs <;> rfl
  · have hm := table_total h (fun X => (potential X:K) * g X) ((heights (a:K)).prod M)
      (by
        intro i j hij
        dsimp only
        rw [height_entry h]
        change _ * tableFn M (pair i j hij) = _
        rw [table_pair]
        unfold entry pick Cells.prod
        split_ifs <;> simp)
    unfold M at hm
    rw [h3, ← size_pair h] at hm
    change covariance g = _
    rw [covariance, avg, avg, h0, zero_div, mul_zero, sub_zero, div_eq_iff hn.ne']
    linarith only [hm]

#print axioms residual_entry
#print axioms witness_id
#print axioms witness_spec
end
end DyckGraph
