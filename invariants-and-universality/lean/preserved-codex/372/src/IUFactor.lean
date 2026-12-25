import IUConstancy

/-! One fixed pair of tapes supplies the actual factor on the lower domain. -/
open Set Function Filter Topology
namespace InvariantsUniversality.ShaniFilter

variable {n : ℕ} {Y : Type} [MeasurableSpace Y] {R : Y → Y → Prop} {π : X n → Y}

def project (x : X n) : Level n := prev (forget x)

theorem project_meas : Measurable (@project n) :=
  Measurable.subtype_mk measurable_subtype_coe.fst

/-- Expose the single section, its pointwise agreement on residual fibers,
and the factor read directly from the original map. -/
theorem fixedFactor (single : SingleRows) (e : Equivalence R)
    (cls : Classifiable R) (hπ : HomB E R π) :
    ∃ (c : Mat) (U : Set (Level n)), MeasurableSet U ∧ U ∈ residual (Level n) ∧
      (∀ p : U, Distinct n p.val.val ∧ ∀ᵇ b, RowAgree π R p.val.val b c) ∧
      ∃ v : ∀ p : U, Tower p.val.val c,
        let h := fun p : U => π (readX p.val.val c (v p))
        HomB (fun p q => shRel p.val q.val) R h ∧
        ∀ᵇ x, ∃ w : project x ∈ U, R (π x) (h ⟨project x,w⟩) := by
  obtain ⟨c,D,hm,hd,sec,whole⟩ :=
    fixColumn (Q := RowAgree π R) (productAgreement single hπ cls)
  let W := D ∩ {p : P n | Distinct n p}
  let U : Set (Level n) := Subtype.val ⁻¹' W
  have hw : W ∈ residual (P n) := inter_mem hd ((distinct_gen n).mono fun _ h => h.1)
  have dense : DenseRange (Subtype.val : Level n → P n) :=
    (dense_of_mem_residual (distinct_gen n)).mono fun p hp => ⟨⟨p,hp.2⟩,rfl⟩
  have vc (p : U) : Tower p.val.val c := by
    obtain ⟨_,_,v,_⟩ := takeGeneric (sec p.val.val p.property.1)
    exact v
  refine ⟨c,U,(hm.inter (distinct_meas n)).preimage measurable_subtype_coe,
    downGeneric IsInducing.subtypeVal dense hw,fun p => ⟨p.property.2,sec _ p.property.1⟩,
    vc,⟨hπ.1.comp ?_,?_⟩,?_⟩
  · exact Measurable.subtype_mk
      ((measurable_subtype_coe.comp measurable_subtype_coe).prodMk measurable_const)
  · intro p q he
    obtain ⟨t,match'⟩ := alignRows p.property.2 q.property.2 he
    obtain ⟨b,⟨v,_,l⟩,w,_,r⟩ := takeGeneric ((sec _ p.property.1).and
      ((pull t).eventually (sec _ q.property.1)))
    exact e.trans (e.symm l) (e.trans (hπ.2 (match' b v w)) r)
  · have key : ∀ᵇ z : P n × Mat, z.1 ∈ W ∧ RowAgree π R z.1 z.2 c :=
      ((tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst).eventually
        (show ∀ᵇ p, p ∈ W from hw)).and whole
    have unpack : ∀ᵇ z : Raw n, z.1 ∈ W ∧ ∃ v : Valid n z.1 z.2.1 ∧ Legal z.2.1 z.2.2,
        ∃ w : Tower z.1 c, R (π ⟨z,v⟩) (π (readX z.1 c w)) := by
      filter_upwards [(pull ((Homeomorph.refl (P n)).prodCongr rows.symm)).eventually key]
        with z hz
      obtain ⟨hw,v,w,rel⟩ := hz
      refine ⟨hw,?_⟩
      change Tower z.1 (rows.symm z.2) at v
      change Tower z.1 c at w
      change R (π (readX z.1 (rows.symm z.2) v)) (π (readX z.1 c w)) at rel
      unfold readX at rel
      simp only [Tower, Homeomorph.apply_symm_apply] at v rel
      exact ⟨v,w,rel⟩
    have dx : DenseRange (Subtype.val : X n → Raw n) :=
      (dense_of_mem_residual generic_X).mono fun z hz => ⟨⟨z,hz⟩,rfl⟩
    filter_upwards [(downGeneric IsInducing.subtypeVal dx).eventually unpack] with x hx
    obtain ⟨hw,_,_,h⟩ := hx
    exact ⟨hw,h⟩

theorem largestForward (single : SingleRows) (e : Equivalence R)
    (cls : Classifiable R) (hπ : HomB E R π) : Factors shRel R project π := by
  obtain ⟨_,U,hm,hd,_,v,h,hr⟩ := fixedFactor single e cls hπ
  exact ⟨U,hm,hd,_,h,hr⟩

theorem forwardTwo (single : SingleRows) (e : Equivalence R)
    (cls : Classifiable R) {f : X 0 → Y} (hf : HomB E R f) :
    ∃ y : Y, ∀ᵇ x, R (f x) y := by
  obtain ⟨U,_,_,h,_,hr⟩ := largestForward single e cls hf
  obtain ⟨z,v,w,_⟩ := takeGeneric (upGeneric generic_X hr)
  let p : U := ⟨project ⟨z,v⟩,w⟩
  refine ⟨h p,?_⟩
  filter_upwards [hr] with x hx
  obtain ⟨u,hu⟩ := hx
  exact (Subsingleton.elim (⟨project x,u⟩ : U) p) ▸ hu

end InvariantsUniversality.ShaniFilter
