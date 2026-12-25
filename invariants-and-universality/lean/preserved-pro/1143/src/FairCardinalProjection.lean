module
public import PrintedLocalMultiplicity1141
@[expose] public section
open Set Function MeasureTheory Filter
open scoped ENNReal NNReal Cardinal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry.RelativeDivisibility
universe u

def ordinalTapeProject {σ τ : Cardinal.{u}} (e : σ.ord.ToType ↪ τ.ord.ToType)
    (w : OrdinalFairTape τ) : OrdinalFairTape σ :=
  fun p => w (e p.1,p.2)

theorem ordinalTapeProject_measurable {σ τ : Cardinal.{u}}
    (e : σ.ord.ToType ↪ τ.ord.ToType) : Measurable (ordinalTapeProject e) := by
  refine measurable_pi_iff.2 fun p => ?_
  exact measurable_pi_apply (e p.1,p.2)

def ordinalStageEmbed {σ τ : Cardinal.{u}} (e : σ.ord.ToType ↪ τ.ord.ToType) :
    LexStage σ ↪ LexStage τ where
  toFun p := toLex (e (ofLex p).1,(ofLex p).2)
  inj' := by
    intro a b h
    have p := congrArg (fun v : LexStage τ => (ofLex v).1) h
    have q := congrArg (fun v : LexStage τ => (ofLex v).2) h
    exact ofLex.injective (Prod.ext (e.injective p) q)

def ordinalTapeExtend {σ τ : Cardinal.{u}} (e : σ.ord.ToType ↪ τ.ord.ToType)
    (w : OrdinalFairTape σ) : OrdinalFairTape τ :=
  by
    classical
    exact fun p => if h : p.1 ∈ range e then w (Classical.choose h,p.2) else fun _ => false

theorem ordinalTapeProject_extend {σ τ : Cardinal.{u}} (e : σ.ord.ToType ↪ τ.ord.ToType)
    (w : OrdinalFairTape σ) : ordinalTapeProject e (ordinalTapeExtend e w)=w := by
  funext p
  have ex : e p.1 ∈ range e := mem_range_self _
  have eq : Classical.choose ex=p.1 := e.injective (Classical.choose_spec ex)
  simp only [ordinalTapeProject,ordinalTapeExtend,dite_eq_left ex]
  rw [eq]

theorem ordinalTapeProject_preserves_fair {σ τ : Cardinal.{u}}
    (e : σ.ord.ToType ↪ τ.ord.ToType) (η : Measure (OrdinalFairTape τ))
    (hη : RelativeFibreShape.Fair (.larger τ) η) :
    RelativeFibreShape.Fair (.larger σ) (η.map (ordinalTapeProject e)) := by
  classical
  intro s w
  let g := ordinalStageEmbed e
  let v := ordinalTapeExtend e w
  have he : ordinalTapeProject e ⁻¹' ordinalCylinder s w = ordinalCylinder (s.map g) v := by
    ext z
    change (∀ p∈s, z (e (ofLex p).1,(ofLex p).2)=w (ofLex p)) ↔
      ∀ p∈s.map g, z (ofLex p)=v (ofLex p)
    constructor
    · intro hz p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_map.1 hp
      have hw := congrFun (ordinalTapeProject_extend e w) (ofLex q)
      exact (hz q hq).trans hw.symm
    · intro hz p hp
      have h' := hz (g p) (Finset.mem_map.2 ⟨p,hp,rfl⟩)
      have hw := congrFun (ordinalTapeProject_extend e w) (ofLex p)
      exact h'.trans hw
  rw [Measure.map_apply (ordinalTapeProject_measurable e) (measurable_ordinalCylinder s w),
    he, hη (s.map g) v, Finset.prod_map]
  rfl

def ordinalCountableRead {τ : Cardinal.{u}} (i : τ.ord.ToType) :
    OrdinalFairTape τ → ULift.{u} FairTape :=
  fun w=>⟨fun n => w (i,n)⟩

theorem ordinalCountableRead_measurable {τ : Cardinal.{u}} (i : τ.ord.ToType) :
    Measurable (ordinalCountableRead i) := by
  let down : ULift.{u} FairTape ≃ᵐ FairTape := MeasurableEquiv.ulift
  exact down.symm.measurable.comp (measurable_pi_iff.2 (fun n => measurable_pi_apply (i,n)))

theorem ordinalCountableRead_preserves_fair {τ : Cardinal.{u}} (i : τ.ord.ToType)
    (η : Measure (OrdinalFairTape τ)) (hη : RelativeFibreShape.Fair (.larger τ) η) :
    RelativeFibreShape.Fair .countable (η.map (ordinalCountableRead i)) := by
  classical
  intro n w
  let down : ULift.{u} FairTape ≃ᵐ FairTape := MeasurableEquiv.ulift
  let g : ℕ ↪ LexStage τ := ⟨fun k => toLex (i,k),fun _ _ h => congrArg (fun v : LexStage τ => (ofLex v).2) h⟩
  let v : OrdinalFairTape τ := fun p => w p.2
  have he : ordinalCountableRead i ⁻¹' (down ⁻¹' fairPrefix n w) =
      ordinalCylinder ((Finset.range n).map g) v := by
    ext z
    change (∀ j<n, z (i,j)=w j) ↔ ∀ p∈(Finset.range n).map g,z (ofLex p)=v (ofLex p)
    constructor
    · intro hz p hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.1 hp
      exact hz j (Finset.mem_range.1 hj)
    · intro hz j hj
      exact hz (g j) (Finset.mem_map.2 ⟨j,Finset.mem_range.2 hj,rfl⟩)
  change η.map (ordinalCountableRead i) (down ⁻¹' fairPrefix n w)=_
  rw [Measure.map_apply (ordinalCountableRead_measurable i) (down.measurable (measurable_fairPrefix n w)),
    he, hη ((Finset.range n).map g) v, Finset.prod_map]
  rfl

theorem fair_shape_cardinal_projection {σ τ : Cardinal.{u}} (hστ : σ≤τ)
    (hσ : σ=0 ∨ ℵ₀≤σ) (s t : RelativeFibreShape.{u})
    (hs : RelativeFibreShape.ofCardinal σ = s) (hr : RelativeFibreShape.ofCardinal τ = t)
    (η : Measure t.Fibre) (ξ : Measure s.Fibre)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ]
    (hη : t.Fair η) (hξ : s.Fair ξ) :
    ∃ f : t.Fibre→s.Fibre, Measurable f ∧ η.map f=ξ := by
  classical
  by_cases ht : σ=τ
  · subst τ
    have hst := hr.symm.trans hs
    cases hst
    exact ⟨id,measurable_id,Measure.map_id.trans (RelativeFibreShape.fair_unique_recovered _ η ξ hη hξ)⟩
  have hlt : σ<τ := lt_of_le_of_ne hστ ht
  have fromFair (f : t.Fibre→s.Fibre) (mf : Measurable f) (hf : s.Fair (η.map f)) :
      η.map f=ξ := by
    let _ : IsProbabilityMeasure (η.map f) := ⟨by
      rw [Measure.map_apply mf MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
    exact s.fair_unique_recovered (η.map f) ξ hf hξ
  by_cases h0 : σ=0
  · have e : s = .point := by simpa [RelativeFibreShape.ofCardinal,h0] using hs.symm
    cases e
    exact ⟨fun _=>⟨()⟩,measurable_const,fromFair _ measurable_const trivial⟩
  have t0 : τ≠0 := fun e => (not_lt_of_ge (show 0≤σ from bot_le)) (e ▸ hlt)
  have sInf : ℵ₀≤σ := hσ.resolve_left h0
  have tω : τ≠ℵ₀ := fun e => (not_lt_of_ge sInf) (e ▸ hlt)
  have e : t = .larger τ := by simpa [RelativeFibreShape.ofCardinal,t0,tω] using hr.symm
  cases e
  by_cases sω : σ=ℵ₀
  · have e : s = .countable := by
      have hb : RelativeFibreShape.ofCardinal σ = .countable := by
        unfold RelativeFibreShape.ofCardinal
        rw [ite_eq_right h0,ite_eq_left sω]
      exact hs.symm.trans hb
    cases e
    obtain ⟨i⟩ : Nonempty τ.ord.ToType := Ordinal.nonempty_toType_iff.2 (mt Cardinal.ord_eq_zero.1 t0)
    exact ⟨ordinalCountableRead i,ordinalCountableRead_measurable i,
      fromFair _ (ordinalCountableRead_measurable i) (ordinalCountableRead_preserves_fair i η hη)⟩
  · have e : s = .larger σ := by simpa [RelativeFibreShape.ofCardinal,h0,sω] using hs.symm
    cases e
    obtain ⟨e⟩ := (Cardinal.le_def σ.ord.ToType τ.ord.ToType).1
      (by simpa only [Cardinal.mk_ord_toType] using hστ)
    exact ⟨ordinalTapeProject e,ordinalTapeProject_measurable e,
      fromFair _ (ordinalTapeProject_measurable e) (ordinalTapeProject_preserves_fair e η hη)⟩

theorem fair_cardinal_projection {σ τ : Cardinal.{u}} (hστ : σ≤τ)
    (hσ : σ=0 ∨ ℵ₀≤σ) (η : Measure (FibreOfCardinal τ)) (ξ : Measure (FibreOfCardinal σ))
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ]
    (hη : (RelativeFibreShape.ofCardinal τ).Fair η)
    (hξ : (RelativeFibreShape.ofCardinal σ).Fair ξ) :
    ∃ f : FibreOfCardinal τ→FibreOfCardinal σ, Measurable f ∧ η.map f=ξ :=
  fair_shape_cardinal_projection hστ hσ _ _ rfl rfl η ξ hη hξ

#print axioms ordinalTapeProject_preserves_fair
#print axioms ordinalCountableRead_preserves_fair
#print axioms fair_cardinal_projection
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
