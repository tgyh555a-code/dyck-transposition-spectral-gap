import GraphLower
namespace DyckGraph
open Finset
noncomputable section
open scoped Classical
variable {a r : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def LastPair (i : Fin (slotCount a r)) := slotCount a r ≤ i.val + 2

variable {i j : Fin (slotCount a r)} {X : Vertex a r}

theorem last_exclusive (hi : LastPair i) (hj : LastPair j) (hne : i ≠ j) (hx : i ∈ X.1) :
    j ∉ X.1 := by
  intro hy
  have hy' : j ∈ X.1.erase i := mem_erase.mpr ⟨hne.symm, hy⟩
  have hc : ((X.1.erase i).erase j).card + 2 = r := by
    rw [card_erase_of_mem hy', card_erase_of_mem hx, X.2.1]
    have hpos := card_pos.mpr ⟨j, hy'⟩
    rw [card_erase_of_mem hx, X.2.1] at hpos
    omega
  have h := X.2.2 (r-2) (by omega)
  have sub : X.1.filter (fun x => x.val < prefixCount a (r-2)) ⊆ (X.1.erase i).erase j := by
    intro x he
    obtain ⟨hx',hx''⟩ := mem_filter.mp he
    unfold LastPair slotCount at hi hj
    unfold prefixCount at hx''
    exact mem_erase.mpr ⟨by rintro rfl; omega, mem_erase.mpr ⟨by rintro rfl; omega, hx'⟩⟩
  have := h.trans (card_le_card sub)
  omega

theorem insert_valid (S : Finset (Fin (slotCount a r))) (hc : S.card+1 = r)
    (hp : ∀ k, k+1 < r → k+1 ≤ (S.filter fun x => x.val < prefixCount a k).card)
    (j : Fin (slotCount a r)) (hj : j ∉ S) : IsVertex a r (insert j S) := by
  have e : (insert j S).card = r := by rw [card_insert_of_not_mem hj, hc]
  refine ⟨e, fun k hk => ?_⟩
  by_cases hl : k+1 < r
  · exact (hp k hl).trans (card_le_card (filter_subset_filter _ (subset_insert j S)))
  have hcut : prefixCount a k = slotCount a r := by unfold prefixCount slotCount; omega
  rw [filter_true_of_mem (fun x _ => hcut.symm ▸ x.isLt), e]
  exact hk

theorem last_exists (ha : 2 ≤ a) (hr : 1 ≤ r) (hi : LastPair i) :
    ∃ X : Vertex a r, i ∈ X.1 := by
  let S (k : ℕ) (h : k ≤ r) := (univ : Finset (Fin k)).image fun x =>
    (⟨x.val, by unfold slotCount; omega⟩ : Fin (slotCount a r))
  have card (k) (h : k ≤ r) : (S k h).card = k := by
    unfold S
    rw [card_image_of_injective, card_univ, Fintype.card_fin]
    intro x y e
    exact Fin.ext (congrArg (fun t : Fin (slotCount a r) => t.val) e)
  let T := S (r-1) (by omega)
  have hn : i ∉ T := by
    intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    unfold LastPair slotCount at hi
    simp only at hi
    omega
  refine ⟨⟨_, insert_valid T (by unfold T; rw [card _ (by omega)]; omega) ?_ i hn⟩, mem_insert_self _ _⟩
  intro k hk
  have hs : S (k+1) hk.le ⊆ T.filter fun x => x.val < prefixCount a k := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_image.mpr ⟨⟨y.val, by omega⟩, mem_univ _, rfl⟩,
      by simp only [prefixCount]; omega⟩
  simpa only [card] using card_le_card hs

def moveLast (hi : LastPair i) (hx : i ∈ X.1)
    (k : Fin (slotCount a r)) (hk : k ∉ X.1) : Vertex a r := by
  refine ⟨_, insert_valid (X.1.erase i) ?_ ?_ k (fun h => hk (mem_erase.mp h).2)⟩
  · have hpos := card_pos.mpr ⟨i,hx⟩
    rw [card_erase_of_mem hx, X.2.1]
    rw [X.2.1] at hpos
    omega
  intro t ht
  apply (X.2.2 t (by omega)).trans
  apply card_le_card
  intro x he
  obtain ⟨h,h'⟩ := mem_filter.mp he
  unfold LastPair slotCount at hi
  unfold prefixCount at h'
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨by rintro rfl; omega, h⟩,h'⟩

theorem last_bijection (hi : LastPair i) (hj : LastPair j) (hne : i ≠ j) :
    (univ.filter fun X : Vertex a r => i ∈ X.1).card =
      (univ.filter fun X : Vertex a r => j ∈ X.1).card := by
  refine card_bij' (fun X h => moveLast hi (X:=X) (mem_filter.mp h).2 j
      (last_exclusive hi hj hne (X:=X) (mem_filter.mp h).2))
    (fun Y h => moveLast hj (X:=Y) (mem_filter.mp h).2 i
      (last_exclusive hj hi hne.symm (X:=Y) (mem_filter.mp h).2)) ?_ ?_ ?_ ?_
  · intro X h; simp [moveLast]
  · intro Y h; simp [moveLast]
  · intro X h
    have hx : i ∈ X.1 := (mem_filter.mp h).2
    have hn : j ∉ X.1.erase i := fun h' => last_exclusive hi hj hne (X:=X) hx (mem_erase.mp h').2
    exact Subtype.ext (by simp [moveLast, erase_insert hn, insert_erase hx])
  · intro Y h
    have hy : j ∈ Y.1 := (mem_filter.mp h).2
    have hn : i ∉ Y.1.erase j := fun h' => last_exclusive hj hi hne.symm (X:=Y) hy (mem_erase.mp h').2
    exact Subtype.ext (by simp [moveLast, erase_insert hn, insert_erase hy])

def contrast (i j : Fin (slotCount a r)) (X : Vertex a r) : K :=
  (if i ∈ X.1 then 1 else 0) - (if j ∈ X.1 then 1 else 0)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem contrast_sum (hi : LastPair i) (hj : LastPair j) (hne : i ≠ j) :
    ∑ X : Vertex a r, (contrast i j X:K) = 0 := by
  simp only [contrast, sum_sub_distrib, ← sum_filter, sum_const, last_bijection hi hj hne, sub_self]

def exits (X : Vertex a r) (i : Fin (slotCount a r)) :=
  univ.filter fun Z : Vertex a r => i ∉ Z.1 ∧ X.1.erase i ⊆ Z.1

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sum_exit (hi : LastPair i) (hx : i ∈ X.1)
    (f : Vertex a r → K) :
    ∑ Z ∈ exits X i, f Z =
      ∑ k ∈ univ \ X.1, if h : k ∉ X.1 then f (moveLast hi (X:=X) hx k h) else 0 := by
  symm
  apply sum_bij (fun k hk => moveLast hi (X:=X) hx k (mem_sdiff.mp hk).2)
  · intro k hk
    have hn : i ≠ k := fun he => (mem_sdiff.mp hk).2 (he ▸ hx)
    exact mem_filter.mpr ⟨mem_univ _, by simp [moveLast,hn], subset_insert _ _⟩
  · intro k hk l hl he
    have he' : insert k (X.1.erase i) = insert l (X.1.erase i) := congrArg Subtype.val he
    have hm : k ∈ insert l (X.1.erase i) := he' ▸ mem_insert_self _ _
    exact (mem_insert.mp hm).resolve_right fun hh => (mem_sdiff.mp hk).2 (mem_erase.mp hh).2
  · intro Z hZ
    obtain ⟨hn,hs⟩ := (mem_filter.mp hZ).2
    have hpos := card_pos.mpr ⟨i,hx⟩
    obtain ⟨k,hk,hk',he,_⟩ := one_extra hs (by rw [card_erase_of_mem hx, Z.2.1, X.2.1]; rw [X.2.1] at hpos; omega)
    have hn' : k ∉ X.1 := fun h => hk' (mem_erase.mpr ⟨by rintro rfl; contradiction,h⟩)
    exact ⟨k, mem_sdiff.mpr ⟨mem_univ _,hn'⟩, Subtype.ext he.symm⟩
  · intro k hk; rw [dif_pos (mem_sdiff.mp hk).2]

theorem arc_exit (hx : i ∈ X.1) {Z : Vertex a r} (hz : i ∉ Z.1) :
    (X.1 \ Z.1).card = 1 ↔ X.1.erase i ⊆ Z.1 := by
  have hm := mem_sdiff.mpr ⟨hx,hz⟩
  constructor
  · intro hc t ht
    by_contra hn
    have hte : t ∈ X.1 \ Z.1 := mem_sdiff.mpr ⟨(mem_erase.mp ht).2, hn⟩
    have e : ({i} : Finset _) = X.1 \ Z.1 :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr hm) (by simp [hc])
    exact (mem_erase.mp ht).1 (mem_singleton.mp (e.symm ▸ hte : t ∈ ({i} : Finset _)))
  · intro hs
    apply card_eq_one.mpr
    refine ⟨i, Subset.antisymm ?_ (singleton_subset_iff.mpr hm)⟩
    intro t ht
    apply mem_singleton.mpr
    by_contra hn
    exact (mem_sdiff.mp ht).2 (hs (mem_erase.mpr ⟨hn,(mem_sdiff.mp ht).1⟩))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem lap_pos (ha : 2 ≤ a) (hi : LastPair i) (hj : LastPair j)
    (hne : i ≠ j) (hx : i ∈ X.1) :
    lap (contrast i j) X = (a:K)+r-1 := by
  have hy := last_exclusive hi hj hne (X:=X) hx
  have e : lap (contrast i j) X = ∑ Z ∈ exits X i, (1 - contrast i j Z : K) := by
    rw [lap, exits, sum_filter]
    refine sum_congr rfl fun Z _ => ?_
    by_cases hz : i ∈ Z.1
    · have hz' := last_exclusive hi hj hne (X:=Z) hz
      simp [contrast,hx,hy,hz,hz']
    · simp only [arc, arc_exit (X:=X) hx (Z:=Z) hz, hz, not_false_eq_true, true_and,
        show (contrast i j X:K) = 1 by simp [contrast,hx,hy]]
      split <;> simp
  have he (k : Fin (slotCount a r)) (hk : k ∈ univ \ X.1) :
      (if h : k ∉ X.1 then (1 - contrast i j (moveLast hi (X:=X) hx k h):K) else 0) =
        1 + if j = k then 1 else 0 := by
    have hn : i ≠ k := fun he => (mem_sdiff.mp hk).2 (he ▸ hx)
    rw [dif_pos (mem_sdiff.mp hk).2]
    simp [contrast, moveLast, hy, hn]
  rw [e, sum_exit hi hx, sum_congr rfl he, sum_add_distrib, sum_const, sum_ite_eq,
    if_pos (mem_sdiff.mpr ⟨mem_univ _,hy⟩), nsmul_eq_mul, card_sdiff (subset_univ _),
    card_univ, Fintype.card_fin, X.2.1]
  have hsize : slotCount a r - r = a+r-2 := by unfold slotCount; omega
  rw [hsize, Nat.cast_sub (by omega : 2 ≤ a+r)]
  push_cast
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem lap_weight (ha : 2 ≤ a) (hi : LastPair i) (hj : LastPair j)
    (hne : i ≠ j) (X : Vertex a r) :
    lap (contrast i j) X * contrast i j X = ((a:K)+r-1) * (contrast i j X)^2 := by
  by_cases hx : i ∈ X.1
  · have hy := last_exclusive hi hj hne (X:=X) hx
    rw [lap_pos ha hi hj hne hx]
    simp [contrast, hx, hy]
  by_cases hy : j ∈ X.1
  · have e : lap (contrast i j) X = -(lap (contrast j i) X : K) := by
      simp only [lap, ← sum_neg_distrib]
      exact sum_congr rfl (fun Z _ => by unfold contrast; ring)
    rw [e, lap_pos ha hj hi hne.symm hy]
    simp [contrast, hx, hy]
  simp [contrast, hx, hy]

theorem sharp_graph (a r : ℕ) (ha : 2 ≤ a) (hr : 1 ≤ r) :
    ∃ f : Vertex a r → K, 0 < variance f ∧ energy f = ((a:K)+r-1)*variance f := by
  have hn : 2 ≤ slotCount a r := by unfold slotCount; omega
  let i : Fin (slotCount a r) := ⟨slotCount a r - 2, by omega⟩
  let j : Fin (slotCount a r) := ⟨slotCount a r - 1, by omega⟩
  have hi : LastPair i := by unfold LastPair i; simp; omega
  have hj : LastPair j := by unfold LastPair j; simp; omega
  have hne : i ≠ j := by
    intro e
    have := congrArg Fin.val e
    dsimp [i,j] at this
    omega
  let f : Vertex a r → K := contrast i j
  have hm : avg f = 0 := by rw [avg, contrast_sum hi hj hne, zero_div]
  have hv : variance f = squares f / size K a r := by
    rw [variance, hm, zero_pow (by decide : 2 ≠ 0), sub_zero]
    rfl
  refine ⟨f, ?_, ?_⟩
  · obtain ⟨X,hx⟩ := last_exists ha hr hi
    have hy := last_exclusive hi hj hne (X:=X) hx
    rw [hv]
    apply div_pos _ (size_pos ha K r)
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨X, mem_univ _, by simp [f,contrast,hx,hy]⟩
  · have he : rawEnergy f = ((a:K)+r-1)*squares f := by
      rw [raw_lap, squares, mul_sum]
      exact sum_congr rfl (fun X _ => lap_weight ha hi hj hne X)
    rw [energy, he, hv, mul_div_assoc]

theorem graph_gap (a r : ℕ) (ha : 2 ≤ a) (hr : 1 ≤ r) :
    (∀ f : Vertex a r → K, ((a:K)+r-1)*variance f ≤ energy f) ∧
    ∃ f : Vertex a r → K, 0 < variance f ∧ energy f = ((a:K)+r-1)*variance f :=
  ⟨poincare a r ha hr, sharp_graph a r ha hr⟩

#print axioms graph_gap
#print axioms lap_pos
#print axioms last_exclusive
#print axioms last_exists
#print axioms contrast_sum
end
end DyckGraph
