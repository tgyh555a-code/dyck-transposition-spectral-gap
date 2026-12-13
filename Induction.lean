import Stars

/-! Conditional induction for the moment pairs of a graph family.
Pairs are (J, covariance). This file does not assert that a concrete
graph satisfies the hypotheses in Inputs. -/
namespace DyckStep
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

set_option maxHeartbeats 1500000

def shift (ρ d : K) := ρ*d/(2+ρ)
def cross (r X z t : K) := X + 2*t*z + (r-1)*t^2

/-- A shifted comparison for the symmetric two-slot layer.
The contracted graph takes a shift t on A, the extra star takes -t.
The two cross terms in z cancel, and the leftover term is 4*t^2. -/
theorem twoSlot {r ρ d X z EA VA T J JA JC : K}
    (hr : 0 < r) (hρ : 0 ≤ ρ)
    (hJA : JA = EA-r*VA) (ha : 0 ≤ JA) (hc : 0 ≤ JC)
    (star : EA/r ≤ cross r X z (-(shift ρ d)))
    (hcEq : (1+ρ)*JC = T + cross r X z (shift ρ d)
      - (r+1)*ρ/(1+ρ)*(d+shift ρ d)^2)
    (hp : T + EA-(r+1)*VA+2*X - (r+1)*(2*ρ)/(2+ρ)*d^2 ≤ (2+ρ)*J) :
    0 ≤ J := by
  have hstar : 0 ≤ EA-(r+1)*VA + cross r X z (-(shift ρ d)) := by
    have hsub : 0 ≤ (1+1/r)*JA := mul_nonneg (add_nonneg zero_le_one
      (div_nonneg zero_le_one hr.le)) ha
    have he : (1+1/r)*JA = EA-(r+1)*VA + EA/r := by
      rw [hJA]
      field_simp
      ring
    rw [he] at hsub
    exact hsub.trans (add_le_add_left star _)
  have heq : T + EA-(r+1)*VA+2*X - (r+1)*(2*ρ)/(2+ρ)*d^2 =
      (1+ρ)*JC + (EA-(r+1)*VA + cross r X z (-(shift ρ d))) + 4*(shift ρ d)^2 := by
    rw [hcEq]
    unfold shift cross
    field_simp
    ring
  rw [heq] at hp
  have hn := (add_nonneg (add_nonneg (mul_nonneg (add_nonneg zero_le_one hρ) hc)
    hstar) (mul_nonneg (by norm_num : (0:K) ≤ 4) (sq_nonneg (shift ρ d)))).trans hp
  exact nonneg_of_mul_nonneg_right hn (by positivity : (0:K) < 2+ρ)

/-- Exact data before the star inequality. The common star normalization
in a one-slot split is the reciprocal of the number of parent vertices. -/
def SplitData (a r JA JB z d J : K) : Prop :=
  ∃ (D : Stars K) (EA VA : K), D.valid (a+r-2) ∧
    D.mesh = p a r * EA ∧
    D.first = w a r * (H a r*d-z) ∧ D.mass = w a r * H a r ∧
    JA = EA-(a+r-2)*VA ∧
    J = p a r*(EA-(a+r-1)*VA) + w a r*JB + D.total - (a+r-1)*p a r*w a r*d^2

theorem fromStars {a r JA JB z d J : K} (ha : 3 ≤ a) (hr : 3 ≤ r)
    (hd : SplitData a r JA JB z d J) :
    s a r*JA + w a r*JB + w a r/H a r*(H a r*d-z)^2
       - (a+r-1)*p a r*w a r*d^2 ≤ J := by
  obtain ⟨D, EA, VA, ok, hm, hi, hc, he, hj⟩ := hd
  have g : 0 < a+r-2 := by linarith
  have a0 : 0 < a := by linarith
  have a1 : 0 < a-1 := by linarith
  have r0 : 0 < r := by linarith
  have H0 : 0 < H a r := div_pos (by positivity) (by positivity)
  have bound := D.centered _ _ _ _ g H0 ok hi hc
  rw [hm] at bound
  have adj : s a r*JA = p a r*(EA-(a+r-1)*VA) + p a r*EA/(a+r-2) := by
    rw [he]
    unfold s
    field_simp
    ring
  rw [adj,hj]
  linarith only [bound]

def CloneStar (r EA X : K) : Prop :=
  ∃ D : Stars K, D.valid r ∧ D.mesh = EA ∧ D.total = X

theorem fromCloneStars {r EA X : K} (hr : 0 < r) (hd : CloneStar r EA X) : EA/r ≤ X := by
  obtain ⟨D,ok,hm,hx⟩ := hd
  rw [← hm, ← hx]
  exact D.basic r hr ok

def Small (a r : ℕ) : Prop :=
  (a = 3 ∧ r = 3) ∨ (a = 4 ∧ r = 3) ∨ (a = 4 ∧ r = 4)

def rankRatio (a : K) := (a^3+a^2+32*a+24)/((a-2)^2*(a+2)*(a+3))

theorem poissonIneq {a J v : K} (ha : 5 ≤ a)
    (hp : ∀ t : K, 0 ≤ J-2*t*v+t^2*(C a 2 * rankRatio a)) :
    v^2 ≤ C a 2 * rankRatio a * J := by
  have a0 : 0 < a := by linarith
  have a2 : 0 < a-2 := by linarith
  have rp : 0 < rankRatio a := div_pos (by positivity) (by positivity)
  have cp := cPos (by linarith : 3 ≤ a) (le_refl (2:K))
  have hp0 := mul_pos cp rp
  generalize heq : C a 2 * rankRatio a = k at hp0 hp ⊢
  have hv := mul_nonneg hp0.le (hp (v/k))
  rw [← sub_nonneg]
  convert hv using 1
  field_simp
  ring

/-- Separate graph obligations. None is discharged merely by declaring this structure.
In the intended interpretation M a r J v means J and v arise from a real
function on G(a,r) with an allowed marking. -/
structure Inputs (M : ℕ → ℕ → K → K → Prop) : Prop where
  base : ∀ a r J v, 2 ≤ a → 1 ≤ r → r ≤ 2 → M a r J v → 0 ≤ J
  poisson : ∀ a J v, 5 ≤ a → M a 2 J v → ∀ t : K, ∃ v',
    M a 2 (J-2*t*v+t^2*(C (a:K) 2 * rankRatio (a:K))) v'
  exceptions : ∀ a r J v, Small a r → M a r J v → Bound a r J v
  clone : ∀ r J v, 3 ≤ r → M 2 r J v → v = 0 ∧
    ∃ (ρ d X z EA VA T JA x JC y : K), 0 ≤ ρ ∧ M 2 (r-1) JA x ∧ M 3 (r-1) JC y ∧
      JA = EA-(r:K)*VA ∧ CloneStar (r:K) EA (cross (r:K) X z (-(shift ρ d))) ∧
      (1+ρ)*JC = T + cross (r:K) X z (shift ρ d)
        - ((r:K)+1)*ρ/(1+ρ)*(d+shift ρ d)^2 ∧
      T + EA-((r:K)+1)*VA+2*X - ((r:K)+1)*(2*ρ)/(2+ρ)*d^2 ≤ (2+ρ)*J
  split : ∀ a r J v, 3 ≤ a → 3 ≤ r → ¬Small a r → M a r J v →
    ∃ (JA x JB z d : K), M (a-1) r JA x ∧ M (a+1) (r-1) JB z ∧
      v = p (a:K) r*x + w (a:K) r*z + u (a:K) r*d ∧
      SplitData (a:K) r JA JB z d J

/-- A double induction. At rank two, the extra covariance assertion is only
needed with head size at least five. -/
theorem conditionalInduction {M : ℕ → ℕ → K → K → Prop} (I : Inputs M)
    (r : ℕ) (hr : 1 ≤ r) :
    ∀ a, 2 ≤ a → ∀ J v, M a r J v → 0 ≤ J ∧
      (3 ≤ r ∨ (r = 2 ∧ 5 ≤ a) → Bound a r J v) := by
  induction r using Nat.strong_induction_on with
  | h r prev =>
    intro a
    induction a using Nat.strong_induction_on with
    | h a left =>
      intro ha J v hm
      by_cases low : r ≤ 2
      · have hJ := I.base a r J v ha hr low hm
        refine ⟨hJ, fun need => ?_⟩
        have a5 : 5 ≤ a := by omega
        have e : r = 2 := by omega
        subst r
        have a5' : (5:K) ≤ a := by exact_mod_cast a5
        have c0 := (cPos (by linarith : (3:K) ≤ a) (le_refl (2:K))).le
        refine ⟨hJ, ?_⟩
        rw [plain a 2 a5]
        norm_num
        have hq : v^2 ≤ C (a:K) 2 * rankRatio (a:K) * J := by
          apply poissonIneq a5'
          intro t
          obtain ⟨v',hm'⟩ := I.poisson a J v a5 hm t
          exact I.base a 2 _ v' ha (by omega) le_rfl hm'
        exact hq.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (rankTwo a5') c0) hJ)
      have h3 : 3 ≤ r := by omega
      suffices h : Bound a r J v from ⟨h.1, fun _ => h⟩
      have lower := prev (r-1) (by omega) (by omega)
      by_cases head : a = 2
      · subst a
        obtain ⟨hv,ρ,d,X,z,EA,VA,T,JA,x,JC,y,hρ,hma,hmc,ee,es,ec,ep⟩ :=
          I.clone r J v h3 hm
        have a0 := (lower 2 (by omega) JA x hma).1
        have c0 := (lower 3 (by omega) JC y hmc).1
        have hpos : (0:K) < r := by exact_mod_cast (show 0 < r by omega)
        exact ⟨twoSlot hpos hρ ee a0 c0 (fromCloneStars hpos es) ec ep, by simp [hv,weight]⟩
      by_cases sm : Small a r
      · exact I.exceptions a r J v sm hm
      obtain ⟨JA,x,JB,z,d,hma,hmb,hv,he⟩ := I.split a r J v (by omega) h3 sm hm
      unfold Small at sm
      have hA := (left (a-1) (by omega) (by omega) JA x hma).2 (Or.inl h3)
      have hB := (lower (a+1) (by omega) JB z hmb).2 (by omega)
      have a3 : 3 ≤ a := by omega
      exact oneSlot a r a3 h3 (by omega) (by omega) hA hB hv
        (fromStars (by exact_mod_cast a3) (by exact_mod_cast h3) he)

#print axioms poissonIneq
#print axioms fromStars
#print axioms twoSlot
#print axioms conditionalInduction
end DyckStep

