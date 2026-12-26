import IU233Reduction

/-! A single identity competitor makes avoidance impossible. At a proper
extension, its realized mask ideal also rules out collapse. -/
open Set Function Filter MeasureTheory
open InvariantsUniversality.PrimeExtension
open scoped Classical
namespace InvariantsUniversality.Resampling.Collision

universe u v

variable {X : ℕ → Type u} [∀ i, MeasurableSpace (X i)]
    {I K : BitIdeal ℕ} {Γ : RankClass} {α : Ordinal.{0}}
    {L : Filter (Bank X)} [L.NeBot]

theorem identity_competitor (inc : Inclusive.{u,v} X I Γ α L)
    {Z : Type v} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {R : Z → Z → Prop} {b : Bank X → Z} (eq : Equivalence R)
    (hr : HasRank Γ α {p : Z × Z | R p.1 p.2}) (mb : Measurable b)
    (obs : Observes I b R) : OneClass L b R := by
  let c : Competitor R Γ α :=
    { D := Z
      F := R
      equivF := eq
      g := id
      mg := measurable_id
      reduces := fun _ _ => Iff.rfl
      N := Unit
      Z := fun _ => Z
      G := fun _ => R
      equivG := fun _ => eq
      rankG := fun _ => hr
      read := fun y _ => y
      mread := measurable_pi_iff.mpr fun _ => measurable_id
      product := fun _ _ => ⟨fun h _ => h,fun h => h ()⟩ }
  let d : Trial X I Γ α :=
    { Y := Z
      R := R
      equivR := eq
      borelR := hr.measurableSet
      f := b
      mf := mb
      obs := obs
      J := Unit
      c := fun _ => c }
  rcases inc d with one | avoid
  · exact one
  · obtain ⟨x,hx⟩ := avoid.exists
    exact (hx () (b x) (eq.refl (b x))).elim

/-- The identity competitor on E_K, transported by the canonical type
lift so the counterexample works at each ambient universe. -/
theorem identity_on_extension (inc : Inclusive.{u,v} X I Γ α L)
    (fin : I.ContainsFinite) (sub : I.sets ⊆ K.sets) (rk : HasRank Γ α K.codes)
    {b : Bank X → Cantor} (mb : Measurable b) (obs : Observes I b K.Rel) :
    OneClass L b K.Rel := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace (ULift.{v} Cantor) := Homeomorph.ulift.isClosedEmbedding.polishSpace
  let R (x y : ULift.{v} Cantor) := K.Rel x.down y.down
  obtain ⟨e,r,_⟩ := fair_joint_identity fin sub rk
  have eq : Equivalence R := ⟨fun _ => e.refl _,fun h => e.symm h,fun h k => e.trans h k⟩
  have hr : HasRank Γ α {p : ULift.{v} Cantor × ULift.{v} Cantor | R p.1 p.2} :=
    r.preimage (Homeomorph.ulift.continuous.prodMap Homeomorph.ulift.continuous)
  have mu : Measurable (ULift.up.{v} ∘ b) := Homeomorph.ulift.symm.continuous.measurable.comp mb
  obtain ⟨z,hz⟩ := identity_competitor inc eq hr mu obs
  exact ⟨z.down,hz⟩

theorem probability_no_extension (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (fin : I.ContainsFinite) (sep : Separated μ)
    (inc : Inclusive.{u,v} X I Γ α (ae (Measure.infinitePi μ))) : NoProperExtension I Γ α := by
  rintro ⟨K,sub,rk,proper⟩
  obtain ⟨_,_,b,mb,obs,j⟩ := probability_converse μ sep sub rk
  exact realization_not_one (measure_tendsto measurePreserving_fst)
    (measure_tendsto measurePreserving_snd) j proper
      (identity_on_extension inc fin sub rk mb obs)

theorem category_no_extension [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
    [∀ i, BorelSpace (X i)] [∀ i, Nontrivial (X i)]
    (fin : I.ContainsFinite) (inc : Inclusive.{u,v} X I Γ α (residual (Bank X))) :
    NoProperExtension I Γ α := by
  have : (residual (Bank X)).NeBot :=
    ⟨fun h => (dense_of_mem_residual (empty_mem_iff_bot.mpr h)).nonempty.ne_empty rfl⟩
  rintro ⟨K,sub,rk,proper⟩
  obtain ⟨_,_,b,mb,obs,j⟩ := category_converse X fin sub rk
  exact realization_not_one (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst)
    (tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd) j proper
      (identity_on_extension inc fin sub rk mb obs)

end InvariantsUniversality.Resampling.Collision
