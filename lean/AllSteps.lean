import Boundary

/-! Discrete assignment of Section 4. The three small positions (3,3) and
(4,3),(4,4) are supplied by the separate finite graph certificates. -/
namespace DyckStep
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def fourth (K : Type*) [Field K] (r : ℕ) : K :=
  if r = 4 then 561/1000 else if r = 5 then 17/25 else if r = 6 then 16/25 else Y 4 r

def weight (K : Type*) [Field K] (a r : ℕ) : K :=
  if a = 2 then 0
  else if a = 3 then
    if r = 3 then 3 else F 3 r 0 (fourth K (r-1))
  else if a = 4 then fourth K r
  else Y a r

set_option maxHeartbeats 2400000

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem plain (a r : ℕ) (ha : 5 ≤ a) : weight K a r = Y (a:K) (r:K) := by
  simp [weight, show a ≠ 2 by omega, show a ≠ 3 by omega, show a ≠ 4 by omega]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem ordinaryFour (r : ℕ) (hr : 7 ≤ r) : fourth K r = Y (4:K) r := by
  simp [fourth, show r ≠ 4 by omega, show r ≠ 5 by omega, show r ≠ 6 by omega]

theorem rightRange (a r : ℕ) (ha : 4 ≤ a) (hr : 2 ≤ r) (h : 5 ≤ a ∨ 3 ≤ r) :
    0 ≤ weight K a r ∧ weight K a r < 1 := by
  have ha' : (4:K) ≤ a := by exact_mod_cast ha
  have hr' : (2:K) ≤ r := by exact_mod_cast hr
  have h' : (5:K) ≤ a ∨ (3:K) ≤ r := by exact_mod_cast h
  have base := yRange ha' hr' h'
  by_cases h4 : a = 4
  · subst a
    norm_num [weight,fourth] at base ⊢
    split_ifs <;> first | exact base | norm_num
  · rw [plain a r (by omega)]
    exact base

theorem fourthStep (r : ℕ) (hr : 5 ≤ r) :
    F 4 (r:K) (weight K 3 r) (weight K 5 (r-1)) ≤ weight K 4 r := by
  by_cases h : 8 ≤ r
  · have h' : (8:K) ≤ r := by exact_mod_cast h
    have l : weight K 3 r = F 3 (r:K) 0 (Y 4 ((r:K)-1)) := by
      simp [weight, show r ≠ 3 by omega, ordinaryFour (r-1) (by omega),
            Nat.cast_sub (show 1 ≤ r by omega)]
    rw [l, plain 5 _ (by omega)]
    have k : weight K 4 r = Y 4 (r:K) := by simp [weight,ordinaryFour r (by omega)]
    rw [k, Nat.cast_sub (show 1 ≤ r by omega)]
    norm_num
    exact columnFour h'
  · have h' : r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases h' with rfl|rfl|rfl <;> norm_num [weight, fourth, Y, F, alpha, beta, delta]

theorem fifthStep (r : ℕ) (hr : 3 ≤ r) :
    F 5 (r:K) (weight K 4 r) (weight K 6 (r-1)) ≤ weight K 5 r := by
  by_cases h : 7 ≤ r
  · have h' : (3:K) ≤ r := by exact_mod_cast hr
    have hb := bulk (show (5:K) ≤ 5 from le_rfl) h'
    norm_num [weight,ordinaryFour r h,Nat.cast_sub (show 1 ≤ r by omega)] at hb ⊢
    exact hb
  · have h' : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases h' with rfl|rfl|rfl|rfl <;> norm_num [weight, fourth, Y, F, alpha, beta, delta]

/-- Every non-base, non-cloning transition in the paper has a valid
right-hand argument and satisfies the required recursion simultaneously. -/
theorem allSteps (a r : ℕ) (ha : 3 ≤ a) (hr : 3 ≤ r)
    (h3 : a = 3 → 4 ≤ r) (h4 : a = 4 → 5 ≤ r) :
    0 ≤ weight K (a+1) (r-1) ∧ weight K (a+1) (r-1) < 1 ∧
    F (a:K) (r:K) (weight K (a-1) r) (weight K (a+1) (r-1)) ≤ weight K a r := by
  have ran := rightRange (K:=K) (a+1) (r-1) (by omega) (by omega) (by omega)
  refine ⟨ran.1,ran.2,?_⟩
  by_cases i : a = 3
  · subst a
    simp [weight, show r ≠ 3 by omega]
  by_cases j : a = 4
  · subst a
    have hb := fourthStep (K:=K) r (h4 rfl)
    norm_num
    exact hb
  by_cases k : a = 5
  · subst a
    have hb := fifthStep (K:=K) r hr
    norm_num
    exact hb
  have ha' : (5:K) ≤ a := by exact_mod_cast (show 5 ≤ a by omega)
  have hr' : (3:K) ≤ r := by exact_mod_cast hr
  rw [plain (a-1) _ (by omega), plain (a+1) _ (by omega), plain a _ (by omega)]
  simp only [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_sub (show 1 ≤ r by omega),
             Nat.cast_add,Nat.cast_one]
  exact bulk ha' hr'

#print axioms rightRange
#print axioms allSteps
end DyckStep

