import TwinEnergy
namespace DyckGraph
open Finset DyckStep
noncomputable section
variable {a r : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem squares_eq (ha : 2 ≤ a) (f : Vertex a r → K) :
    squares f = size K a r * (variance f + (avg f)^2) := by
  rw [variance, sub_add_cancel, ← sum_avg ha]
  rfl

theorem mixture (f : Vertex a r → K) {N m ρ u v U V D : K}
    (hn : 0 < N) (hp : 0 < m+ρ) (hc : size K a r = (m+ρ)*N)
    (hs : (∑ X, f X) = N*(m*u+ρ*v))
    (hq : squares f = N*(m*(U+u^2)+ρ*(V+v^2))+D) :
    (m+ρ)*defect f = (rawEnergy f - ((a:K)+r-1)*D)/N -
      ((a:K)+r-1)*(m*U+ρ*V) - ((a:K)+r-1)*(m*ρ)/(m+ρ)*(u-v)^2 := by
  have hm : avg f = (m*u+ρ*v)/(m+ρ) := by
    rw [avg, hs, hc]
    field_simp
    ring
  have hv : (m+ρ)*variance f = m*U+ρ*V + D/N + (m*ρ)/(m+ρ)*(u-v)^2 := by
    rw [variance, hm]
    change (m+ρ)*(squares f / size K a r - _) = _
    rw [hq, hc]
    field_simp
    ring
  rw [defect, mul_sub, mul_left_comm (m+ρ) ((a:K)+r-1), hv, energy, hc]
  field_simp
  ring

local notation "h₂" => (by decide : 2 ≤ (2:ℕ))
local notation "h₃" => (by decide : 2 ≤ (3:ℕ))
local notation "h₄" => (by decide : 2 ≤ (4:ℕ))
variable (hr : 1 ≤ r)
def ratio (K : Type*) [Field K] (k : ℕ) := size K 4 (k-1) / size K 2 k

theorem ratio_pos (r : ℕ) : 0 < ratio K r :=
  div_pos (size_pos h₄ K _) (size_pos h₂ K _)

theorem size_B (r : ℕ) : size K 4 (r-1) = ratio K r * size K 2 r :=
  (div_mul_cancel₀ _ (size_pos h₂ K r).ne').symm

theorem pair_sums (f : Vertex 2 (r+1) → K) :
    let F := midpoint (f ∘ L) (f ∘ R hr)
    let G := f ∘ B hr
    (∑ V, f V) = 2*(∑ X, F X) + ∑ Y, G Y ∧
    squares f = 2*squares F + squares G + 2*spread (f ∘ L) (f ∘ R hr) := by
  dsimp only
  constructor
  · rw [twin_sum hr, mul_sum]
    apply congrArg (· + ∑ Y, f (B hr Y))
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun X _ => by simp only [midpoint, Function.comp_apply]; ring)
  · unfold squares spread
    rw [twin_sum hr]
    rw [add_right_comm (2 * _) (∑ Y, ((f ∘ B hr) Y)^2)]
    apply congrArg (· + ∑ Y, (f (B hr Y))^2)
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun X _ => by simp only [midpoint, Function.comp_apply]; ring)

include hr in
theorem twin_size : size K 2 (r+1) = (2+ratio K r) * size K 2 r := by
  have e := twin_sum hr (fun _ => (1:K))
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at e
  change size K 2 (r+1) = size K 2 r + size K 2 r + size K 4 (r-1) at e
  rw [e, size_B]
  ring

def twinTerm (F : Vertex 2 r → K) (G : Vertex 4 (r-1) → K) :=
  energy F - ((r:K)+2)*variance F +
    ratio K r * (energy G - ((r:K)+2)*variance G)

theorem twin_defect (f : Vertex 2 (r+1) → K) :
    let F := midpoint (f ∘ L) (f ∘ R hr)
    let G := f ∘ B hr
    twinTerm F G + energy F - ((r:K)+2)*variance F +
      2*(crossEnergy h₃ hr F G / size K 2 r) -
      ((r:K)+2)*(2*ratio K r)/(2+ratio K r)*(avg F - avg G)^2 ≤
      (2+ratio K r)*defect f := by
  let F := midpoint (f ∘ L) (f ∘ R hr)
  let G := f ∘ B hr
  let D := 2*spread (f ∘ L) (f ∘ R hr)
  have hn := size_pos h₂ K r
  have hp := ratio_pos (K:=K) r
  have hs : (∑ X, f X) = size K 2 r * (2*avg F+ratio K r*avg G) := by
    rw [(pair_sums hr f).1]
    change 2*(∑ X, F X) + (∑ Y, G Y) = _
    rw [sum_avg h₂ F, sum_avg h₄ G, size_B]
    ring
  have hq : squares f = size K 2 r *
      (2*(variance F+(avg F)^2)+ratio K r*(variance G+(avg G)^2))+D := by
    rw [(pair_sums hr f).2]
    change 2*squares F + squares G + D = _
    rw [squares_eq h₂ F, squares_eq h₄ G, size_B]
    ring
  have he : 2*energy F + ratio K r * energy G + 2*(crossEnergy h₃ hr F G / size K 2 r)
      ≤ (rawEnergy f - ((r:K)+2)*D)/size K 2 r := by
    have ht : 2*rawEnergy F + rawEnergy G + 2*crossEnergy h₃ hr F G +
        ((r:K)+2)*D ≤ rawEnergy f := twin_lower hr f
    rw [raw_eq h₂ F, raw_eq h₄ G, size_B] at ht
    rw [le_div_iff₀ hn, add_mul, mul_assoc (2:K) (_ / _), div_mul_cancel₀ _ hn.ne']
    linarith only [ht]
  rw [mixture f hn (by positivity : (0:K) < 2+ratio K r) (twin_size hr) hs hq]
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    show (2:K) + (r+1) - 1 = r+2 by ring]
  dsimp only [twinTerm, F, G] at *
  linarith only [he]

#print axioms mixture
#print axioms twin_defect
end
end DyckGraph
