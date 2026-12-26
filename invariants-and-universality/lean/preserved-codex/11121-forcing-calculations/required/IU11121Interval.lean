import IU11121Quotient

/-! Literal open interval, for both the input and the noise in the
simultaneous realization. No exceptional endpoint is left to a change of f. -/
open Set Cardinal MeasureTheory ProbabilityTheory Function unitInterval
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureExtensions
namespace IU11121.Colored

abbrev U := ↥openUniformUnit
noncomputable def leb : Measure U := Measure.comap Subtype.val (volume : Measure ℝ)
def intoI (x : U) : I := ⟨x.val,Ioo_subset_Icc_self x.property⟩

theorem intoI_meas : Measurable intoI := measurable_subtype_coe.subtype_mk

theorem intoI_law : leb.map intoI = (volume : Measure I) := by
  apply (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective
  rw [Measure.map_map measurable_subtype_coe intoI_meas]
  change (Measure.comap Subtype.val (volume : Measure ℝ)).map (Subtype.val : U → ℝ) =
    (Measure.comap Subtype.val (volume : Measure ℝ)).map (Subtype.val : I → ℝ)
  rw [map_comap_subtype_coe measurableSet_Ioo, map_comap_subtype_coe measurableSet_Icc,
    restrict_Ioo_eq_restrict_Icc]

theorem leb_prob : IsProbabilityMeasure leb := by
  constructor
  have e := congrArg (fun m : Measure I => m univ) intoI_law
  simpa only [Measure.map_apply intoI_meas MeasurableSet.univ,preimage_univ,measure_univ] using e

theorem leb_atomless : NullSingletonClass leb := by
  constructor
  intro x
  rw [leb,comap_subtype_coe_apply measurableSet_Ioo,image_singleton,measure_singleton]

def OpenSimultaneous (s : U → U) : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (Q : Kernel U Y) [IsMarkovKernel Q], ∃ T : U → U → Y,
      Measurable (uncurry T) ∧ (∀ x, leb.map (T x) = Q x) ∧
      UniversalTrace Q (fun x => T x (s x)) ∧
      ∀ μ : Measure U, IsProbabilityMeasure μ → NullSingletonClass μ →
        rawGraphFamily μ (fun x => T x (s x)) = Principal μ Q

theorem open_synthesis {J : Type} [Nonempty J]
    (size : #J = ℵ_ 2) (ch : (𝔠 : Cardinal.{0}) = ℵ_ 2)
    (r : J → U) (block : J × ℕ → J) (support : U → Set J)
    (small : ∀ x, (support x).Countable) (hb : BlockHits leb r block)
    (avoid : ∀ D : Set (U × U), MeasurableSet D →
      ∃ C : Set J, C.Countable ∧ ∀ x j, j ∉ support x → j ∉ C →
        leb (Prod.mk x ⁻¹' D) = 0 → (x,r j) ∉ D) :
    (∃ idx : U → J, Injective idx ∧ (∀ x, idx x ∉ support x) ∧
      OpenSimultaneous (r ∘ idx)) ∧
    (∃ f : U → I, (rawGraphFamily leb f).Nonempty ∧
      ∀ θ ∈ rawGraphFamily leb f, ¬ AffineExtremeLift (rawGraphFamily leb f) θ) := by
  have : IsProbabilityMeasure leb := leb_prob
  have : NullSingletonClass leb := leb_atomless
  let _ : StandardBorelSpace U := (show MeasurableSet openUniformUnit from measurableSet_Ioo).standardBorel
  have hU : ¬Countable U := by
    intro h
    exact one_ne_zero (measure_univ.symm.trans ((countable_univ (α := U)).measure_zero leb))
  have blocks : BlockHits volume (intoI ∘ r) block := by
    refine ⟨hb.1,?_⟩
    intro S mS pos
    rw [← intoI_law,Measure.map_apply intoI_meas mS] at pos
    exact hb.2 _ (intoI_meas mS) pos
  have off (D : Set (U × I)) (mD : MeasurableSet D) :
      ∃ C : Set J, C.Countable ∧ ∀ x j, j ∉ support x → j ∉ C →
        volume (Prod.mk x ⁻¹' D) = 0 → (x,(intoI ∘ r) j) ∉ D := by
    obtain ⟨C,hC,o⟩ := avoid _ ((measurable_fst.prodMk (intoI_meas.comp measurable_snd)) mD)
    refine ⟨C,hC,?_⟩
    intro x j hx hj z
    rw [← intoI_law,Measure.map_apply intoI_meas (measurable_prodMk_left mD)] at z
    exact o x j hx hj z
  obtain ⟨idx,_,inj,free,_,sim,none⟩ := carlson_synthesis hU size ch _ _ support small blocks off
  refine ⟨⟨idx,inj,free,?_⟩,none leb leb_prob leb_atomless⟩
  intro Y _ _ _ Q _
  obtain ⟨T,mt,law,tr,all⟩ := sim Q
  refine ⟨fun x u => T x (intoI u),mt.comp (measurable_fst.prodMk (intoI_meas.comp measurable_snd)),
    ?_,tr,all⟩
  intro x
  have mx : Measurable (T x) := mt.comp measurable_prodMk_left
  rw [← law x,← intoI_law,Measure.map_map mx intoI_meas]
  rfl

#print axioms open_synthesis
end IU11121.Colored
