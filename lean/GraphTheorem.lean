import Poisson
namespace DyckGraph
open DyckStep
noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem inputs (h33 : Estimate K 3 3) (h43 : Estimate K 4 3) (h44 : Estimate K 4 4) :
    Inputs (Moments (K:=K)) where
  base := low
  poisson := poisson
  clone := clone
  split := fun a r J v ha hr _ => split a r J v ha hr
  exceptions := by
    rintro a r J v hs ⟨f,rfl,rfl⟩
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h33 f
    · exact h43 f
    · exact h44 f

theorem of_three_estimates (h33 : Estimate K 3 3) (h43 : Estimate K 4 3)
    (h44 : Estimate K 4 4) (a r : ℕ) (ha : 2 ≤ a) (hr : 1 ≤ r) : Poincare K a r := by
  intro f
  exact sub_nonneg.mp (conditionalInduction (inputs h33 h43 h44) r hr a ha
    (defect f) (covariance f) ⟨f,rfl,rfl⟩).1

theorem rank_three_head_two : Poincare K 2 3 :=
  twoSlot_concrete (by decide) (rank_two (by decide)) (rank_two (by decide))

#print axioms rank_three_head_two
#print axioms inputs
#print axioms of_three_estimates
end
end DyckGraph
