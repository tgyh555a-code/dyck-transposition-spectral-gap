import Shifted
namespace DyckGraph
open Finset DyckStep
noncomputable section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
local notation "h₃" => (by decide : 2 ≤ (3:ℕ))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem zero_cov {r : ℕ} (f : Vertex 2 r → K) : covariance f = 0 := by
  simp [covariance, mu, avg, potential_two]

theorem clone (r : ℕ) (J v : K) (hr : 3 ≤ r) (hm : Moments 2 r J v) :
    v = 0 ∧ ∃ (ρ d X z EA VA T JA x JC y : K), 0 ≤ ρ ∧
      Moments 2 (r-1) JA x ∧ Moments 3 (r-1) JC y ∧
      JA = EA-(r:K)*VA ∧ CloneStar (r:K) EA (cross (r:K) X z (-(shift ρ d))) ∧
      (1+ρ)*JC = T + cross (r:K) X z (shift ρ d)
        - ((r:K)+1)*ρ/(1+ρ)*(d+shift ρ d)^2 ∧
      T + EA-((r:K)+1)*VA+2*X - ((r:K)+1)*(2*ρ)/(2+ρ)*d^2 ≤ (2+ρ)*J := by
  cases r with
  | zero => omega
  | succ k =>
    obtain ⟨f, rfl, rfl⟩ := hm
    have hk : 1 ≤ k := by omega
    let F := midpoint (f ∘ L) (f ∘ R hk)
    let G := f ∘ B hk
    let d := avg F - avg G
    let t := shift (ratio K k) d
    let g := joinLayers hk (translate F t) G
    refine ⟨zero_cov f, ratio K k, d, crossEnergy h₃ hk F G / size K 2 k, offset hk F G,
      energy F, variance F, twinTerm F G, defect F, covariance F, defect g, covariance g,
      (ratio_pos k).le, ⟨F, rfl, rfl⟩, ⟨g, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [defect]
      push_cast
      ring
    · rw [Nat.cast_succ]
      exact shifted_stars hk F G (-t)
    · have e := joined_defect hk (translate F t) G
      obtain ⟨eE, em, eV⟩ := translated F t
      rw [twinTerm, eE, em, eV, shifted_cross,
        show avg F + t - avg G = d + t by unfold d; ring] at e
      rw [Nat.cast_succ, show (k:K)+1+1 = k+2 by ring]
      exact e
    · rw [Nat.cast_succ, show (k:K)+1+1 = k+2 by ring]
      exact twin_defect hk f

def Poincare (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a r : ℕ) : Prop :=
  ∀ f : Vertex a r → K, ((a:K)+r-1)*variance f ≤ energy f

theorem twoSlot_concrete {r : ℕ} (hr : 3 ≤ r) (hA : Poincare K 2 (r-1))
    (hC : Poincare K 3 (r-1)) : Poincare K 2 r := by
  intro f
  obtain ⟨_,ρ,d,X,z,EA,VA,T,JA,x,JC,y,hρ,⟨F,hF,_⟩,⟨g,hg,_⟩,ee,es,ec,ep⟩ :=
    clone r (defect f) (covariance f) hr ⟨f, rfl, rfl⟩
  have a0 : 0 ≤ JA := hF.symm ▸ (show 0 ≤ defect F from sub_nonneg.mpr (hA F))
  have c0 : 0 ≤ JC := hg.symm ▸ (show 0 ≤ defect g from sub_nonneg.mpr (hC g))
  have hpos : (0:K) < r := by exact_mod_cast (show 0 < r by omega)
  exact sub_nonneg.mp (twoSlot hpos hρ ee a0 c0 (fromCloneStars hpos es) ec ep)

#print axioms clone
#print axioms twoSlot_concrete
end
end DyckGraph
