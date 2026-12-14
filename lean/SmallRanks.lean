import Case33
import Case43
import Certified
namespace DyckGraph
open DyckStep
noncomputable section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem estimate33 : Estimate K 3 3 := by
  apply certified vs33 nodup_33 complete_33 (by decide) 54 5 (by decide) _ _ checked_33
  all_goals norm_num [C, weight]

theorem estimate43 : Estimate K 4 3 := by
  apply certified vs43 nodup_43 complete_43 (by decide) 112 9 (by decide) _ _ checked_43
  all_goals norm_num [C, weight, fourth, Y]

theorem poincare44 : Poincare K 4 4 := by
  have h24 : Poincare K 2 4 := twoSlot_concrete (by decide) rank_three_head_two
    (fun f => sub_nonneg.mp (estimate33 f).1)
  have e24 : Estimate K 2 4 := by
    intro f
    refine ⟨sub_nonneg.mpr (h24 f), ?_⟩
    simp [zero_cov, weight]
  have e34 : Estimate K 3 4 := oneSlot_concrete (by decide) (by decide)
    (by unfold Small; omega) e24 estimate43
  have e53 : Estimate K 5 3 := oneSlot_concrete (by decide) (by decide)
    (by unfold Small; omega) estimate43 (rank_two_bound (by decide))
  intro f
  have he := fromStars (by norm_num : (3:K) ≤ (4:ℕ)) (by norm_num : (3:K) ≤ (4:ℕ))
    (split_data (by decide) (by decide) f)
  have hz := e53 (f ∘ present (by decide : 2 ≤ (4:ℕ)) (by decide : 1 ≤ (4:ℕ)))
  have hx := e34 (f ∘ absent (by decide : 2 ≤ (4:ℕ)) (by decide : 1 ≤ (4:ℕ)))
  have hh := rightRange (K:=K) 5 3 (by decide) (by decide) (by omega)
  have hl := scaleNonneg (K:=K) 3 4 (by decide) (by decide)
  have hv := covariance_split (by decide : 3 ≤ (4:ℕ)) (by decide : 3 ≤ (4:ℕ)) f
  have hxx := hx.2
  have hzz := hz.2
  norm_num at he hxx hzz hl hv
  apply sub_nonneg.mp
  change 0 ≤ defect f
  exact (transfer (a:=(4:K)) (r:=(4:K)) (by norm_num) (by norm_num)
    hx.1 hz.1 (l:=weight K 3 4) (y:=weight K 5 3) (by norm_num; exact hl)
    hh.1 hh.2 le_rfl (by norm_num; exact hxx) (by norm_num; exact hzz) hv (by norm_num; exact he)).1

#print axioms estimate33
#print axioms estimate43
#print axioms poincare44
end
end DyckGraph
