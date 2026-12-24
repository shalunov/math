import IUCompactFibreOrdinaryCantor

open Set Function Filter MeasureTheory MeasurableSpace Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.CountableNovikov
open PrimeExtension PrimeChain

/-- Arbitrary Polish target, retaining its original topology on each
compact piece. Continuous pullback to a compact cube and subsequent
exact image, not a bare Borel recoding of target compactness. -/
theorem ordinary_polish_target_compact_decomposition {Y : Type*}
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {P : Set (Cantor×Y)} (mP : MeasurableSet P)
    (sP : ∀ x,IsSigmaCompact (Prod.mk x ⁻¹' P)) :
    ∃ D : ℕ→Set (Cantor×Y),(∀ n,MeasurableSet (D n)) ∧
      (∀ n x,IsCompact (Prod.mk x ⁻¹' D n)) ∧ (⋃ n,D n)=P := by
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let : SeparableSpace Y := SecondCountableTopology.to_separableSpace
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  let H := ℕ→unitInterval
  obtain ⟨e,he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X:=Y)
  let j : Cantor×Y→Cantor×H := Prod.map id e
  have hj : MeasurableEmbedding j := MeasurableEmbedding.id.prodMap
    (he.continuous.measurableEmbedding he.injective)
  let B : Set (Cantor×H) := j '' P
  have mB : MeasurableSet B := hj.measurableSet_image' mP
  have eq (x : Cantor) : Prod.mk x ⁻¹' B = e '' (Prod.mk x ⁻¹' P) := by
    ext y
    constructor
    · rintro ⟨⟨x',z⟩,hz,heq⟩
      change (x',e z)=(x,y) at heq
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj heq
      subst x'
      exact ⟨z,hz,h₂⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(x,z),hz,rfl⟩
  let q : Cantor→H := cantorToHilbert
  have cq : Continuous q := cantorToHilbert_continuous
  have sq : Surjective q := cantorToHilbert_surjective
  let C : Set (Cantor×Cantor) := (Prod.map id q) ⁻¹' B
  have mC : MeasurableSet C := mB.preimage
    (measurable_fst.prodMk (cq.measurable.comp measurable_snd))
  have sC (x : Cantor) : IsSigmaCompact (fibreSection C x) := by
    obtain ⟨K,hK,eK⟩ := sP x
    refine ⟨fun n=>q ⁻¹' (e '' K n),fun n=>((hK n).image he.continuous).isClosed.preimage cq |>.isCompact,?_⟩
    change _ = q ⁻¹' (Prod.mk x ⁻¹' B)
    rw [eq,← eK,image_iUnion,preimage_iUnion]
  obtain ⟨F,uF⟩ := ordinary_cantor_compact_decomposition mC sC
  let J (n : ℕ) : Set ((Cantor×Y)×Cantor) :=
    {p | (p.1.1,p.2)∈(F n).graph ∧ e p.1.2=q p.2}
  have mJ (n : ℕ) : MeasurableSet (J n) := by
    exact ((F n).graph_borel.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
      (((he.continuous.measurable.comp (measurable_snd.comp measurable_fst)).eq
        (cq.measurable.comp measurable_snd)).setOf)
  have cJ (n : ℕ) (p : Cantor×Y) : IsCompact (Prod.mk p ⁻¹' J n) := by
    have h : Prod.mk p ⁻¹' J n = fibreSection (F n).graph p.1 ∩ q ⁻¹' {e p.2} :=
      Set.ext (fun z=>and_congr_right (fun _=>eq_comm))
    rw [h]
    exact (((F n).section_closed p.1).inter (isClosed_singleton.preimage cq)).isCompact
  let D (n : ℕ) := Prod.fst '' J n
  have mD (n : ℕ) : MeasurableSet (D n) := compact_graph_projection_borel (mJ n) (cJ n)
  have img (n : ℕ) (x : Cantor) :
      e '' (Prod.mk x ⁻¹' D n)=q '' fibreSection (F n).graph x := by
    ext v
    constructor
    · rintro ⟨y,⟨⟨⟨x',y'⟩,z⟩,⟨h,heq⟩,eqP⟩,rfl⟩
      change (x',y')=(x,y) at eqP
      obtain ⟨ex,ey⟩ := Prod.mk.inj eqP
      subst x'
      subst y'
      exact ⟨z,h,heq.symm⟩
    · rintro ⟨z,hz,rfl⟩
      have hC : (x,z)∈C := uF ▸ mem_iUnion.mpr ⟨n,hz⟩
      have hB : q z∈Prod.mk x ⁻¹' B := hC
      rw [eq x] at hB
      obtain ⟨y,_hy,hy⟩ := hB
      exact ⟨y,⟨((x,y),z),⟨hz,hy⟩,rfl⟩,hy⟩
  have cD (n : ℕ) (x : Cantor) : IsCompact (Prod.mk x ⁻¹' D n) := by
    apply he.isInducing.isCompact_iff.mpr
    rw [img]
    exact ((F n).section_compact x).image cq
  refine ⟨D,mD,cD,?_⟩
  ext ⟨x,y⟩
  rw [mem_iUnion]
  constructor
  · rintro ⟨n,⟨⟨⟨x',y'⟩,z⟩,⟨h,heq⟩,eqP⟩⟩
    change (x',y')=(x,y) at eqP
    obtain ⟨ex,ey⟩ := Prod.mk.inj eqP
    subst x'
    subst y'
    have hC : (x,z)∈C := uF ▸ mem_iUnion.mpr ⟨n,h⟩
    have hB : q z∈Prod.mk x ⁻¹' B := hC
    rw [eq x,← heq] at hB
    obtain ⟨y',hy,eh⟩ := hB
    rwa [he.injective eh] at hy
  · intro hxy
    obtain ⟨z,hz⟩ := sq (e y)
    have hB : q z∈Prod.mk x ⁻¹' B := by
      rw [eq x,hz]
      exact mem_image_of_mem _ hxy
    have hC : (x,z)∈C := hB
    rw [← uF] at hC
    obtain ⟨n,hn⟩ := mem_iUnion.mp hC
    exact ⟨n,⟨((x,y),z),⟨hn,hz.symm⟩,rfl⟩⟩

/-- Full ordinary Saint-Raymond: arbitrary standard Borel input, Polish
target, and actual sigma-compact sections of one Borel graph. -/
theorem ordinary_borel_compact_decomposition {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {P : Set (X×Y)} (mP : MeasurableSet P)
    (sP : ∀ x,IsSigmaCompact (Prod.mk x ⁻¹' P)) :
    ∃ D : ℕ→Set (X×Y),(∀ n,MeasurableSet (D n)) ∧
      (∀ n x,IsCompact (Prod.mk x ⁻¹' D n)) ∧ (⋃ n,D n)=P := by
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace Cantor := PolishSpace.mk
  obtain ⟨e,me,he⟩ : ∃ e : X→Cantor,Measurable e ∧ Injective e :=
    measurable_injection_nat_bool_of_countablySeparated X
  let j : X×Y→Cantor×Y := Prod.map e id
  have hj : MeasurableEmbedding j := (me.measurableEmbedding he).prodMap MeasurableEmbedding.id
  let B : Set (Cantor×Y) := j '' P
  have mB : MeasurableSet B := hj.measurableSet_image' mP
  have eq (x : X) : Prod.mk (e x) ⁻¹' B = Prod.mk x ⁻¹' P := by
    ext y
    constructor
    · rintro ⟨⟨x',y'⟩,h,eh⟩
      change (e x',y')=(e x,y) at eh
      obtain ⟨ex,ey⟩ := Prod.mk.inj eh
      rwa [he ex,ey] at h
    · exact fun h=>⟨(x,y),h,rfl⟩
  have sB (x : Cantor) : IsSigmaCompact (Prod.mk x ⁻¹' B) := by
    by_cases h : x∈range e
    · obtain ⟨x,rfl⟩ := h
      rw [eq]
      exact sP x
    · suffices hz : Prod.mk x ⁻¹' B=∅ by rw [hz];exact isSigmaCompact_empty
      exact eq_empty_iff_forall_notMem.mpr (by
        rintro y ⟨⟨x',y'⟩,_,eq⟩
        exact h ⟨x',congrArg Prod.fst eq⟩)
  obtain ⟨D,mD,cD,uD⟩ := ordinary_polish_target_compact_decomposition mB sB
  refine ⟨fun n=>j ⁻¹' D n,fun n=>(mD n).preimage hj.measurable,fun n x=>cD n (e x),?_⟩
  rw [← preimage_iUnion,uD]
  exact hj.injective.preimage_image P

end InvariantsUniversality.CountableNovikov
