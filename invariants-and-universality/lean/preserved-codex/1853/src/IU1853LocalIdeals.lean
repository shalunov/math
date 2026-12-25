import IU1853GeneratedClass

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation

universe u
variable {N : Type u}

/-- Restrict the printed ideal to the actual subtype of a piece. -/
def restricted (I : PrintedIdeal N) (A : Set N) : PrintedIdeal A where
  carrier := {S | Subtype.val '' S ∈ I.carrier}
  finite_mem := fun h => I.finite_mem (h.image _)
  subset_mem := fun h hB => I.subset_mem (image_mono h) hB
  union_mem := by
    intro S T hS hT
    change Subtype.val '' (S ∪ T) ∈ I.carrier
    rw [image_union]
    exact I.union_mem hS hT

/-- Only infinite pieces give generators. Finite pieces are collected
and absorbed at the direct sum step. -/
def GoodOn (I : PrintedIdeal N) (A : Set N) : Prop :=
  A.Infinite → GeneratedClass (restricted I A)

theorem printedIdeal_eq_of_carrier_eq {I J : PrintedIdeal N} (h : I.carrier = J.carrier) :
    I = J := by
  cases I
  cases J
  cases h
  rfl

theorem polar_restricted (I : PrintedIdeal N) (A : Set N) :
    polar (restricted I A) = restricted (polar I) A := by
  apply printedIdeal_eq_of_carrier_eq
  ext S
  constructor
  · intro h B hB
    have hsub : (Subtype.val : A → N) ⁻¹' B ∈ (restricted I A).carrier :=
      I.subset_mem (image_preimage_subset _ _) hB
    have hf := (h _ hsub).image (Subtype.val : A → N)
    rwa [inter_comm, image_inter_preimage, inter_comm] at hf
  · intro h T hT
    apply Set.Finite.of_finite_image (f := (Subtype.val : A → N)) _ Subtype.val_injective.injOn
    rw [image_inter Subtype.val_injective]
    exact h _ hT

theorem GoodOn.polar {I : PrintedIdeal N} {A : Set N} (h : GoodOn I A) :
    GoodOn (polar I) A := by
  intro ha
  rw [← polar_restricted]
  exact .perp (h ha)

theorem GoodOn.of_polar {I : PrintedIdeal N} {A : Set N} (hf : IsFrechet I)
    (h : GoodOn (InvariantsUniversality.Return.CountableSeparation.polar I) A) : GoodOn I A := by
  have hh := h.polar
  rwa [printedIdeal_eq_of_carrier_eq (polar_polar_carrier hf)] at hh

theorem generated_of_univ [Countable N] [Infinite N] {I : PrintedIdeal N}
    (h : GoodOn I univ) : GeneratedClass I := by
  refine GeneratedClass.iso (Equiv.Set.univ N) ?_ (h Set.infinite_univ)
  intro S
  change S ∈ I.carrier ↔ (Equiv.Set.univ N) '' ((Equiv.Set.univ N) ⁻¹' S) ∈ I.carrier
  rw [image_preimage_eq _ (Equiv.Set.univ N).surjective]

theorem goodOn_of_mem [Countable N] {I : PrintedIdeal N} {A : Set N}
    (h : A ∈ I.carrier) : GoodOn I A := by
  intro ha
  let _ : Infinite A := ha.to_subtype
  have e : restricted I A = polar (finiteIdeal A) := by
    apply printedIdeal_eq_of_carrier_eq
    rw [polar_finiteIdeal_carrier]
    apply Set.eq_univ_of_forall
    intro T
    exact I.subset_mem (by rintro _ ⟨x,_,rfl⟩; exact x.property) h
  rw [e]
  exact .perp (.fin A)

/-- Leave the common part fixed and use a bijection on the two
countably infinite remainders. -/
theorem exists_equiv_fixing_common [Countable N] {E W A : Set N}
    (hew : E ⊆ W) (hea : E ⊆ A) (hw : (W \ E).Infinite) (ha : (A \ E).Infinite) :
    ∃ e : W ≃ A, ∀ x : W, x.val ∈ E → (e x).val = x.val := by
  classical
  let B := W \ E
  let C := A \ E
  let _ : Infinite B := hw.to_subtype
  let _ : Infinite C := ha.to_subtype
  obtain ⟨f⟩ : Nonempty (B ≃ C) := nonempty_equiv_of_countable
  have hb : Disjoint E B := disjoint_sdiff_right
  have hc : Disjoint E C := disjoint_sdiff_right
  have h : ∃ e : ↥(E ∪ B) ≃ ↥(E ∪ C), ∀ x : ↥(E ∪ B), x.val ∈ E → (e x).val = x.val := by
    refine ⟨(Equiv.Set.union hb).trans
      ((Equiv.sumCongr (Equiv.refl E) f).trans (Equiv.Set.union hc).symm), ?_⟩
    intro x hx
    rw [Equiv.trans_apply, Equiv.Set.union_apply_left hb hx]
    rfl
  rwa [show E ∪ B = W from union_sdiff_cancel hew,
    show E ∪ C = A from union_sdiff_cancel hea] at h

/-- Finite extra points are absorbed into an infinite member of the
ideal, if one exists. Otherwise the extended ideal is exactly Fin. -/
theorem goodOn_of_finite_extension [Countable N] {I : PrintedIdeal N} {W A : Set N}
    (hw : GoodOn I W) (hs : W ⊆ A) (hd : (A \ W).Finite) : GoodOn I A := by
  classical
  intro ha
  by_cases hex : ∃ B ⊆ W, B ∈ I.carrier ∧ B.Infinite
  · obtain ⟨B,hbw,hb,hbi⟩ := hex
    let E := W \ B
    have hew : E ⊆ W := sdiff_subset
    have hea : E ⊆ A := hew.trans hs
    have hwe : W \ E = B := sdiff_sdiff_cancel_left hbw
    have hwi : (W \ E).Infinite := by rwa [hwe]
    have hai : (A \ E).Infinite := hwi.mono fun _ hx => ⟨hs hx.1,hx.2⟩
    obtain ⟨e,he⟩ := exists_equiv_fixing_common hew hea hwi hai
    have hsmall : A \ E ∈ I.carrier := by
      apply I.subset_mem _ (I.union_mem hb (I.finite_mem hd))
      intro x hx
      by_cases h : x ∈ W
      · exact Or.inl (hwe ▸ (show x ∈ W \ E from ⟨h,hx.2⟩))
      · exact Or.inr ⟨hx.1,h⟩
    refine GeneratedClass.iso e ?_ (hw (hbi.mono hbw))
    intro T
    change Subtype.val '' T ∈ I.carrier ↔ Subtype.val '' (e ⁻¹' T) ∈ I.carrier
    constructor
    · intro hT
      apply I.subset_mem _ (I.union_mem hT hsmall)
      rintro _ ⟨x,hx,rfl⟩
      by_cases hxE : x.val ∈ E
      · exact Or.inl ⟨e x,hx,he x hxE⟩
      · exact Or.inr ⟨hs x.property,hxE⟩
    · intro hT
      apply I.subset_mem _ (I.union_mem hT hsmall)
      rintro _ ⟨x,hx,rfl⟩
      by_cases hxE : x.val ∈ E
      · let y : W := ⟨x.val,hew hxE⟩
        have hxy : e y = x := Subtype.ext (he y hxE)
        exact Or.inl ⟨y,show e y ∈ T from hxy.symm ▸ hx,rfl⟩
      · exact Or.inr ⟨x.property,hxE⟩
  · let _ : Infinite A := ha.to_subtype
    have hf : restricted I A = finiteIdeal A := by
      apply printedIdeal_eq_of_carrier_eq
      ext T
      constructor
      · intro ht
        let U := (Subtype.val : A → N) '' T
        have hu : U ∈ I.carrier := ht
        have hfin : (U ∩ W).Finite := by
          by_contra h
          exact hex ⟨U ∩ W,inter_subset_right,I.subset_mem inter_subset_left hu,h⟩
        have huf : U.Finite := by
          apply (hfin.union hd).subset
          intro x hx
          by_cases hxw : x ∈ W
          · exact Or.inl ⟨hx,hxw⟩
          · obtain ⟨y,_,rfl⟩ := hx
            exact Or.inr ⟨y.property,hxw⟩
        exact huf.of_finite_image Subtype.val_injective.injOn
      · exact fun ht => (restricted I A).finite_mem ht
    rw [hf]
    exact .fin A

#print axioms polar_restricted
#print axioms GoodOn.polar
#print axioms GoodOn.of_polar
#print axioms generated_of_univ
#print axioms goodOn_of_mem
#print axioms exists_equiv_fixing_common
#print axioms goodOn_of_finite_extension

end InvariantsUniversality.Return.CountableSeparation
