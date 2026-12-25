import IU1853SectionMatrices

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type} {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}

/-- For a section below the earlier matrix, both levels read the same
prefix at the successor of the section's rank. -/
theorem Normalized.extends_iff (hp : Normalized a b P) (ha : StrictMono a)
    (hb : StrictMono b) {l l' : ℕ} {w z : ι → BinNode} {y : BinNode}
    (hw : w ∈ vectorLevel a l) (hz : z ∈ vectorLevel a l') (hle : l ≤ l')
    (he : Extends w z) (hy : InTree b y) (ht : Tall b y l) : P z y ↔ P w y := by
  obtain ⟨j,hj⟩ := hy
  have hjl : j < l := hb.lt_iff_lt.1 (hj.symm.trans_lt ht)
  have hread : (fun i => (w i).take (a (j+1))) = (fun i => (z i).take (a (j+1))) := by
    funext i
    have hprefix := List.prefix_iff_eq_take.1 (he i)
    rw [hw i] at hprefix
    rw [hprefix,List.take_take,min_eq_left (ha.monotone (show j+1 ≤ l from hjl))]
  rw [hp j y hj l' (hjl.trans_le hle) z hz,hp j y hj l hjl w hw,hread]

variable {r : ι → BinNode} {k l l' : ℕ} {M M' : ι → Set BinNode} {Y : Set BinNode}

/-- Keep only descendants of the previous factors. Every product
vector in the pruned matrix has one earlier witness that works
simultaneously for all earlier sections, with both truth values. -/
theorem matrix_splice_read (ha : StrictMono a) (hb : StrictMono b) (hp : Normalized a b P)
    (hl : OnLevel a l M) (hm : CoversAbove a k r M) (hl' : OnLevel a l' M')
    (hm' : CoversAbove a l r M') (hle : l ≤ l') :
    ∃ N, OnLevel a l' N ∧ CoversAbove a k r N ∧ (∀ i, N i ⊆ M' i) ∧
      ∀ z, InProduct N z → ∃ w, InProduct M w ∧ Extends w z ∧
        ∀ y, InTree b y → Tall b y l → (P z y ↔ P w y) := by
  let N (i : ι) := {v ∈ M' i | ∃ u ∈ M i, u <+: v}
  refine ⟨N,fun i v hv => hl' i v hv.1,?_,fun _ _ hv => hv.1,?_⟩
  · intro i x hx hr
    obtain ⟨u,hu,hxu⟩ := hm i x hx hr
    obtain ⟨v,hv,huv⟩ := hm' i u (hl i u hu) (hr.trans hxu)
    exact ⟨v,⟨hv,u,hu,huv⟩,hxu.trans huv⟩
  · intro z hz
    choose w hw he using fun i => (hz i).2
    have hwl : w ∈ vectorLevel a l := fun i => hl i _ (hw i)
    have hzl : z ∈ vectorLevel a l' := fun i => hl' i _ (hz i).1
    exact ⟨w,hw,he,fun _ hy ht => hp.extends_iff ha hb hwl hzl hle he hy ht⟩

/-- The avoidance splice of Todorcevic, Lemma 3.15. -/
theorem matrix_splice (ha : StrictMono a) (hb : StrictMono b) (hp : Normalized a b P)
    (hl : OnLevel a l M) (hm : CoversAbove a k r M) (hl' : OnLevel a l' M')
    (hm' : CoversAbove a l r M') (hle : l ≤ l')
    (hY : ∀ y ∈ Y, InTree b y ∧ Tall b y l)
    (havoid : ∀ y ∈ Y, ∀ z, InProduct M z → ¬ P z y) :
    ∃ N, OnLevel a l' N ∧ CoversAbove a k r N ∧ (∀ i, N i ⊆ M' i) ∧
      ∀ y ∈ Y, ∀ z, InProduct N z → ¬ P z y := by
  obtain ⟨N,hn,hc,hs,hread⟩ := matrix_splice_read ha hb hp hl hm hl' hm' hle
  refine ⟨N,hn,hc,hs,?_⟩
  intro y hy z hz hzy
  obtain ⟨w,hw,_,he⟩ := hread z hz
  exact havoid y hy w hw ((he y (hY y hy).1 (hY y hy).2).1 hzy)

/-- The same pruning retains positive sections in Lemma 3.16. -/
theorem matrix_splice_positive (ha : StrictMono a) (hb : StrictMono b) (hp : Normalized a b P)
    (hl : OnLevel a l M) (hm : CoversAbove a k r M) (hl' : OnLevel a l' M')
    (hm' : CoversAbove a l r M') (hle : l ≤ l')
    (hY : ∀ y ∈ Y, InTree b y ∧ Tall b y l)
    (hpos : ∀ y ∈ Y, ∀ z, InProduct M z → P z y) :
    ∃ N, OnLevel a l' N ∧ CoversAbove a k r N ∧ (∀ i, N i ⊆ M' i) ∧
      ∀ y ∈ Y, ∀ z, InProduct N z → P z y := by
  obtain ⟨N,hn,hc,hs,hread⟩ := matrix_splice_read ha hb hp hl hm hl' hm' hle
  refine ⟨N,hn,hc,hs,?_⟩
  intro y hy z hz
  obtain ⟨w,hw,_,he⟩ := hread z hz
  exact (he y (hY y hy).1 (hY y hy).2).2 (hpos y hy w hw)

#print axioms Normalized.extends_iff
#print axioms matrix_splice_read
#print axioms matrix_splice
#print axioms matrix_splice_positive

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
