import Sharp
import Mathlib.Data.Nat.Choose.Basic
namespace DyckGraph
open Finset
noncomputable section

/-- A Dyck word is represented by the positions of its up steps.
The inequality tests the height after every prefix, including the endpoints. -/
def IsWord (n : ℕ) (S : Finset (Fin (2*n))) : Prop :=
  S.card = n ∧ ∀ m, m ≤ 2*n → m ≤ 2*(S.filter fun i => i.val < m).card

def Word (n : ℕ) := {S : Finset (Fin (2*n)) // IsWord n S}

instance wordFintype (n : ℕ) : Fintype (Word n) := by
  classical
  unfold Word
  exact inferInstance

variable {n : ℕ} (hn : 2 ≤ n)

def firstStep : Fin (2*n) := ⟨0, by omega⟩
def interior (x : Fin (slotCount 2 (n-1))) : Fin (2*n) :=
  ⟨x.val + 1, by
    have h := x.isLt
    unfold slotCount at h
    omega⟩

theorem interior_inj : Function.Injective (interior hn) := by
  intro x y e
  have h := congrArg Fin.val e
  simp only [interior] at h
  exact Fin.ext (Nat.succ.inj h)

theorem no_first (S : Finset (Fin (slotCount 2 (n-1)))) :
    firstStep hn ∉ S.image (interior hn) := by
  rintro h
  obtain ⟨x,_,e⟩ := mem_image.mp h
  have := congrArg Fin.val e
  simp [interior, firstStep] at this

def expand (S : Finset (Fin (slotCount 2 (n-1)))) :=
  insert (firstStep hn) (S.image (interior hn))

theorem expanded_card (S : Finset (Fin (slotCount 2 (n-1)))) :
    (expand hn S).card = S.card+1 := by
  rw [expand, card_insert_of_not_mem (no_first hn S), card_image_of_injective _ (interior_inj hn)]

theorem expanded_prefix (S : Finset (Fin (slotCount 2 (n-1)))) (k : ℕ) :
    ((expand hn S).filter fun i => i.val < k+1).card =
      (S.filter fun i => i.val < k).card + 1 := by
  have e : (S.image (interior hn)).filter (fun i => i.val < k+1) =
      (S.filter fun i => i.val < k).image (interior hn) := by
    rw [filter_image]
    simp [interior]
  rw [expand, filter_insert, if_pos (show (firstStep hn).val < k+1 from Nat.succ_pos _), e,
    card_insert_of_not_mem (no_first hn _), card_image_of_injective _ (interior_inj hn)]

theorem expanded_iff (S : Finset (Fin (slotCount 2 (n-1)))) :
    IsWord n (expand hn S) ↔ IsVertex 2 (n-1) S := by
  rw [IsWord, expanded_card]
  constructor
  · rintro ⟨hc,hp⟩
    refine ⟨by omega, fun j hj => ?_⟩
    have e := hp (prefixCount 2 j+1) (by unfold prefixCount; omega)
    rw [expanded_prefix] at e
    unfold prefixCount at *
    omega
  · rintro ⟨hc,hp⟩
    refine ⟨by omega, fun m hm => ?_⟩
    by_cases he : m = 2*n
    · subst m
      rw [filter_true_of_mem (fun x _ => x.isLt), expanded_card, hc]
      omega
    cases m with
    | zero => omega
    | succ k =>
      rw [expanded_prefix]
      by_cases hk : k < 2
      · omega
      let j := k/2 - 1
      have hj : j < n-1 := by dsimp [j]; omega
      have hcut : prefixCount 2 j ≤ k := by unfold prefixCount j; omega
      have sub : S.filter (fun x => x.val < prefixCount 2 j) ⊆ S.filter (fun x => x.val < k) :=
        fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, lt_of_lt_of_le (mem_filter.mp hx).2 hcut⟩
      have h := (hp j hj).trans (card_le_card sub)
      unfold j at h
      omega

theorem word_endpoints (Z : Word n) :
    firstStep hn ∈ Z.1 ∧ ∀ i ∈ Z.1, i.val < 2*n-1 := by
  have h1 := Z.2.2 1 (by omega)
  have h2 := Z.2.2 (2*n-1) (by omega)
  have hc := Z.2.1
  constructor
  · obtain ⟨i, hi⟩ := card_pos.mp
      (show 0 < (Z.1.filter fun i => i.val < 1).card by omega)
    obtain ⟨hi,hlt⟩ := mem_filter.mp hi
    have e : i = firstStep hn := Fin.ext (by dsimp [firstStep]; omega)
    exact e ▸ hi
  · have e : (Z.1.filter fun i => i.val < 2*n-1) = Z.1 :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    intro i hi
    exact (mem_filter.mp (show i ∈ Z.1.filter (fun i => i.val < 2*n-1) by rw [e]; exact hi)).2

def toWord (X : Vertex 2 (n-1)) : Word n :=
  ⟨_, (expanded_iff hn X.1).mpr X.2⟩

def wordEquiv : Vertex 2 (n-1) ≃ Word n :=
  Equiv.ofBijective (toWord hn) (by
    constructor
    · intro X Y e
      have he : expand hn X.1 = expand hn Y.1 := congrArg Subtype.val e
      have hh := congrArg (fun T => erase T (firstStep hn)) he
      dsimp only [expand] at hh
      rw [erase_insert (no_first hn _), erase_insert (no_first hn _)] at hh
      exact Subtype.ext ((image_injective (interior_inj hn)) hh)
    intro Z
    let S := univ.filter (fun x => interior hn x ∈ Z.1)
    obtain ⟨hz,he⟩ := word_endpoints hn Z
    have e : expand hn S = Z.1 := by
      ext i
      rw [expand, mem_insert, mem_image]
      constructor
      · rintro (rfl|⟨x,hx,rfl⟩)
        · exact hz
        · exact (mem_filter.mp hx).2
      · intro hi
        by_cases hf : i = firstStep hn
        · exact Or.inl hf
        have hpos : 0 < i.val := by
          apply Nat.pos_of_ne_zero
          intro h
          exact hf (Fin.ext (by dsimp [firstStep]; omega))
        have hl := he i hi
        let x : Fin (slotCount 2 (n-1)) := ⟨i.val-1, by unfold slotCount; omega⟩
        have hxe : interior hn x = i := Fin.ext (by dsimp [interior, x]; omega)
        exact Or.inr ⟨x, mem_filter.mpr ⟨mem_univ _, hxe.symm ▸ hi⟩, hxe⟩
    exact ⟨⟨S, (expanded_iff hn S).mp (by rw [e]; exact Z.2)⟩, Subtype.ext e⟩)

def Word.Adj (X Y : Word n) : Prop :=
  (X.1 \ Y.1).card = 1 ∧ (Y.1 \ X.1).card = 1

theorem word_adj (X Y : Vertex 2 (n-1)) :
    Word.Adj (wordEquiv hn X) (wordEquiv hn Y) ↔ Adj X Y := by
  change Word.Adj (toWord hn X) (toWord hn Y) ↔ _
  simp only [Word.Adj, toWord, expand, insert_sdiff_insert, sdiff_insert_of_not_mem
    (no_first hn _), ← image_sdiff _ _ (interior_inj hn), card_image_of_injective _ (interior_inj hn),
    Adj]

open scoped Classical
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Word.avg (f : Word n → K) := (∑ X, f X) / (Fintype.card (Word n):K)

def Word.variance (f : Word n → K) := Word.avg (fun X => (f X)^2) - (Word.avg f)^2

def Word.energy (f : Word n → K) :=
  (∑ X, ∑ Z, if Word.Adj X Z then (f X - f Z)^2 else 0) / 2 / (Fintype.card (Word n):K)

/-- Each legal exchange has one proposing unordered pair. Holding moves contribute zero. -/
def Word.proposalEnergy (f : Word n → K) := Word.energy f / ((2*n).choose 2:K)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem word_average (f : Word n → K) : Word.avg f = avg (f ∘ wordEquiv hn) := by
  rw [Word.avg, ← Equiv.sum_comp (wordEquiv hn) f, ← Fintype.card_congr (wordEquiv hn)]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem word_variance (f : Word n → K) :
    Word.variance f = variance (f ∘ wordEquiv hn) := by
  rw [Word.variance, word_average hn, word_average hn f]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem word_energy (f : Word n → K) : Word.energy f = energy (f ∘ wordEquiv hn) := by
  unfold Word.energy energy rawEnergy size
  rw [← Fintype.card_congr (wordEquiv hn), ← Equiv.sum_comp (wordEquiv hn)]
  congr 2
  apply sum_congr rfl
  intro X _
  rw [← Equiv.sum_comp (wordEquiv hn)]
  simp only [word_adj, edge, Function.comp_apply]

include hn in
theorem dyck_gap :
    (∀ f : Word n → K, (n:K)*Word.variance f ≤ Word.energy f) ∧
    ∃ f : Word n → K, 0 < Word.variance f ∧ Word.energy f = (n:K)*Word.variance f := by
  have h := graph_gap (K:=K) 2 (n-1) (by decide) (by omega)
  have hc : ((2:ℕ):K) + ((n-1:ℕ):K) - 1 = n := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  rw [hc] at h
  constructor
  · intro f
    rw [word_energy hn, word_variance hn]
    exact h.1 _
  obtain ⟨g,hg,he⟩ := h.2
  refine ⟨g ∘ (wordEquiv hn).symm, ?_⟩
  have e : (g ∘ (wordEquiv hn).symm) ∘ wordEquiv hn = g := by ext; simp
  rw [word_variance hn, word_energy hn, e]
  exact ⟨hg,he⟩

include hn in
theorem proposal_gap :
    (∀ f : Word n → K, (1/(2*(n:K)-1))*Word.variance f ≤ Word.proposalEnergy f) ∧
    ∃ f : Word n → K, 0 < Word.variance f ∧
      Word.proposalEnergy f = (1/(2*(n:K)-1))*Word.variance f := by
  have hp : (2:K) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (n:K) := by linarith
  have h2 : 0 < 2*(n:K)-1 := by linarith
  have hc : ((2*n).choose 2 : K) = (n:K)*(2*n-1) := by
    rw [Nat.choose_two_right, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2*n)]
    push_cast
    rfl
  have c0 : (0:K) < (2*n).choose 2 := by rw [hc]; exact mul_pos h1 h2
  have he (x : K) : 1/(2*(n:K)-1)*x * ((2*n).choose 2:K) = n*x := by
    rw [hc]
    field_simp
    ring
  obtain ⟨hall, f, hf, hE⟩ := dyck_gap (K:=K) hn
  constructor
  · intro g
    rw [Word.proposalEnergy, le_div_iff₀ c0, he]
    exact hall g
  · exact ⟨f,hf, by rw [Word.proposalEnergy, div_eq_iff c0.ne', he, hE]⟩

#print axioms expanded_iff
#print axioms wordEquiv
#print axioms word_adj
#print axioms word_energy
#print axioms dyck_gap
#print axioms proposal_gap
end
end DyckGraph
