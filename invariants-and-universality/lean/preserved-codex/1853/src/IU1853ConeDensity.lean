import IU1853SectionMatrices

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

/-- Every subcone of the witnessing cone keeps the original density. -/
theorem Somewhere.restrict_cone {b : ℕ → ℕ} {X : Set BinNode} {t u : BinNode}
    (hx : ∀ y ∈ X, InTree b y) (ht : DenseAbove b X t) (hu : InTree b u)
    (htu : t <+: u) : Somewhere b {y | y ∈ X ∧ u <+: y} := by
  refine ⟨fun y hy => hx y hy.1,u,hu,?_⟩
  intro v hv huv
  obtain ⟨y,hy,hvy⟩ := ht v hv (htu.trans huv)
  exact ⟨y,⟨hy,huv.trans hvy⟩,hvy⟩

theorem Somewhere.dense_at_larger {b : ℕ → ℕ} {X : Set BinNode}
    (h : Somewhere b X) (hb : StrictMono b) (k : ℕ) :
    ∃ l ≥ k, ∃ t : BinNode, t.length = b l ∧ DenseAbove b X t := by
  obtain ⟨_,t,⟨j,hj⟩,ht⟩ := h
  let l := max k j
  have hlen : t.length ≤ b l := hj.trans_le (hb.monotone (le_max_right _ _))
  refine ⟨l,le_max_left _ _,padLevel (b l) t,padLevel_length hlen,?_⟩
  exact fun u hu hp => ht u hu ((padLevel_prefix _ _).trans hp)

/-- If the section conclusion fails, every subcone of a dense
restriction contains a bad point for each fixed coverage level n.
Otherwise that subcone itself would witness the section conclusion. -/
theorem failure_bad_dense {ι : Type} {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}
    {E : BinNode → ℕ → Prop} {k : ℕ} {X Y : Set BinNode} {t : BinNode}
    (h : ¬ SectionConclusion a b P E k X) (hs : Y ⊆ X) (hy : ∀ y ∈ Y, InTree b y)
    (ht : DenseAbove b Y t) (n : ℕ) :
    DenseAbove b {y | y ∈ Y ∧ Bad a P E k n y} t := by
  intro u hu htu
  by_contra hn
  apply h
  refine ⟨n,{y | y ∈ Y ∧ u <+: y},fun _ h' => hs h'.1,
    Somewhere.restrict_cone hy ht hu htu,?_⟩
  exact fun y h' hbad => hn ⟨y,⟨h'.1,hbad⟩,h'.2⟩

theorem successors_finite (b : ℕ → ℕ) (l : ℕ) (t : BinNode) :
    {u : BinNode | u.length = b (l+1) ∧ t <+: u}.Finite :=
  (List.finite_length_eq Bool (b (l+1))).subset fun _ h => h.1

#print axioms Somewhere.restrict_cone
#print axioms Somewhere.dense_at_larger
#print axioms failure_bad_dense
#print axioms successors_finite

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
