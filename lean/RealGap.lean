import DyckWords
import Mathlib.Data.Real.Basic

namespace DyckGraph
open Finset
noncomputable section

def quotients {α : Type} (E V : (α → ℝ) → ℝ) : Set ℝ :=
  {q | ∃ f, 0 < V f ∧ q = E f / V f}

theorem least_quotient {α : Type} (E V : (α → ℝ) → ℝ) (c : ℝ)
    (h : (∀ f, c * V f ≤ E f) ∧ ∃ f, 0 < V f ∧ E f = c * V f) :
    IsLeast (quotients E V) c := by
  obtain ⟨h, f, hf, he⟩ := h
  refine ⟨⟨f, hf, (eq_div_iff hf.ne').mpr he.symm⟩, ?_⟩
  rintro q ⟨g, hg, rfl⟩
  exact (le_div_iff₀ hg).mpr (h g)

theorem real_graph_gap (a r : ℕ) (ha : 2 ≤ a) (hr : 1 ≤ r) :
    IsLeast (quotients (energy (a:=a) (r:=r)) variance) ((a:ℝ) + r - 1) :=
  least_quotient _ _ _ (graph_gap a r ha hr)

theorem real_dyck_gap (n : ℕ) (hn : 2 ≤ n) :
    IsLeast (quotients (Word.energy (n:=n)) Word.variance) (n:ℝ) :=
  least_quotient _ _ _ (dyck_gap hn)

theorem real_proposal_gap (n : ℕ) (hn : 2 ≤ n) :
    IsLeast (quotients (Word.proposalEnergy (n:=n)) Word.variance) (1 / (2 * (n:ℝ) - 1)) :=
  least_quotient _ _ _ (proposal_gap hn)

#print axioms real_graph_gap
#print axioms real_dyck_gap
#print axioms real_proposal_gap
end
end DyckGraph
