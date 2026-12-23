module
public import SharpRepairFrontierMaps
import all SharpRepairFrontierMaps
public section

open Filter Set Function MeasureTheory
open scoped ENNReal Topology
open InvariantsUniversality.Transport.Transfer
namespace InvariantsUniversality.Transport.SpatialCharts

/-- Pairing in the initial physical measurable space, in the actual
specified group neighborhood. -/
def LocalPairingOn {G X : Type*} [Group G] [TopologicalSpace G]
    [MulAction G X] [MeasurableSpace X] (μ : Measure X) (B : Set X) : Prop :=
  ∀ D : Set X, MeasurableSet D → D ⊆ B → μ D ≠ ∞ → 0 < μ D →
    ∀ V : Set G, IsOpen V → (1 : G) ∈ V →
      ∃ k ∈ V, ∃ C : Set X, MeasurableSet C ∧ 0 < μ C ∧ C ⊆ D ∧
        (fun x => k • x) '' C ⊆ D ∧ Disjoint C ((fun x => k • x) '' C)

theorem LocalPairingOn.image {G X Y : Type*} [Group G] [TopologicalSpace G]
    [MulAction G X] [MulAction G Y] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {B : Set X} (hp : LocalPairingOn (G:=G) μ B) {e : X → Y}
    (me : MeasurableEmbedding e) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    LocalPairingOn (G:=G) (μ.map e) (e '' B) := by
  intro D mD hD hF hP V oV eV
  have hM : μ (e ⁻¹' D) = (μ.map e) D := (Measure.map_apply me.measurable mD).symm
  obtain ⟨k,hk,C,mC,hC,hsub,hMove,hDis⟩ :=
    hp (e ⁻¹' D) (me.measurable mD) (fun x hx => me.injective.mem_set_image.1 (hD hx))
      (hM.symm ▸ hF) (hM.symm ▸ hP) V oV eV
  have hCE : (μ.map e) (e '' C) = μ C := by rw [me.map_apply, preimage_image_eq _ me.injective]
  have hEq : (fun y : Y => k • y) '' (e '' C) = e '' ((fun x : X => k • x) '' C) := by
    rw [image_image,image_image]
    exact congrArg (fun f : X → Y => f '' C) (funext fun x => (he k x).symm)
  refine ⟨k,hk,e '' C,me.measurableSet_image' mC,hCE.symm ▸ hC,?_,?_,?_⟩
  · exact image_subset_iff.2 hsub
  · rw [hEq]
    exact image_subset_iff.2 hMove
  · rw [hEq]
    exact disjoint_image_of_injective me.injective hDis

private theorem exists_chart_family_sigmaFinite {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] (mAct : Measurable (fun w : G × X => w.1 • w.2))
    (μ : Measure X) [SigmaFinite μ] (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {B : Set X} (mB : MeasurableSet B) (hp : LocalPairingOn (G:=G) μ B)
    {U : Set G} (oU : IsOpen U) (eU : (1 : G) ∈ U) :
    ∃ H : Set (LocalSpatialChart G X μ U), H.Countable ∧
      (∀ J ∈ H, J.carrier ⊆ B ∧ 0 < μ J.carrier ∧ μ J.carrier ≠ ∞) ∧
      H.PairwiseDisjoint LocalSpatialChart.carrier ∧ μ (B \ ⋃ J ∈ H, J.carrier) = 0 := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h =>
    refine ⟨∅, countable_empty, by simp, by simp, ?_⟩
    rw [Subsingleton.elim (B \ ⋃ J ∈ (∅ : Set (LocalSpatialChart G X μ U)), J.carrier) ∅,
      measure_empty]
  | inr h =>
    obtain ⟨M⟩ := borel_action_compact_continuous_realization mAct
    let _top := M.topology
    let _meas := @borel M.Space M.topology
    let _borel : BorelSpace M.Space := ⟨rfl⟩
    let _act := M.action
    let _polish := M.polish
    let _cont := M.continuousAction
    let e := M.embed
    let Λ := μ.map e
    let _ : SigmaFinite Λ := M.embedding.sigmaFinite_map
    have hPres' (g : G) : MeasurePreserving (fun y : M.Space => g • y) Λ Λ := by
      have mG : Measurable (fun y : M.Space => g • y) := (continuous_const.smul continuous_id).measurable
      refine ⟨mG,?_⟩
      change (μ.map e).map (fun y => g • y) = μ.map e
      calc
        _ = μ.map ((fun y => g • y) ∘ e) := Measure.map_map mG M.embedding.measurable
        _ = μ.map (e ∘ (fun x : X => g • x)) :=
          congrArg (Measure.map · μ) (funext fun x => (M.equivariant g x).symm)
        _ = _ := by rw [← Measure.map_map M.embedding.measurable (hμ g).measurable,(hμ g).map_eq]
    have hP := LocalPairingOn.image hp M.embedding M.equivariant
    let := TopologicalSpace.upgradeIsCompletelyMetrizable G
    obtain ⟨F,hF,hs,hD,h0⟩ :=
      local_spatial_charts_sigmaFinite Λ hPres' (M.embedding.measurableSet_image' mB) hP oU eU
    let pull (J : F) : LocalSpatialChart G X μ U :=
      pullback_local_spatial_chart μ M.embedding M.equivariant J.val
        ((hs J.val J.property).1.trans (image_subset_range _ _))
    let H := Set.range pull
    have hPull (J : F) : (pull J).carrier = e ⁻¹' J.val.carrier := rfl
    let hFtype : Countable F := hF.to_subtype
    refine ⟨H,countable_range pull,?_,?_,?_⟩
    · rintro Q ⟨J,rfl⟩
      rw [hPull,← Measure.map_apply M.embedding.measurable J.val.measurableCarrier]
      have hOld := hs J.val J.property
      exact ⟨fun x hx => (M.embedding.injective.mem_set_image.1 ((hOld.1) hx)),hOld.2⟩
    · rintro _ ⟨J,rfl⟩ _ ⟨K,rfl⟩ hd
      have hJK : J.val ≠ K.val := fun h => hd (congrArg pull (Subtype.ext h))
      change Disjoint (pull J).carrier (pull K).carrier
      rw [hPull,hPull]
      exact (hD J.property K.property hJK).preimage e
    · have hSet : B \ ⋃ J ∈ H, J.carrier = e ⁻¹' (e '' B \ ⋃ J ∈ F, J.carrier) := by
        ext x
        constructor
        · rintro ⟨hx,hn⟩
          refine ⟨⟨x,hx,rfl⟩,?_⟩
          intro h
          obtain ⟨J,hJ,hxJ⟩ := mem_iUnion₂.1 h
          have hh : x ∈ (pull ⟨J,hJ⟩).carrier := hxJ
          exact hn (mem_iUnion₂.2 ⟨pull ⟨J,hJ⟩,mem_range_self _,hh⟩)
        · rintro ⟨hx,hn⟩
          refine ⟨M.embedding.injective.mem_set_image.1 hx,?_⟩
          intro h
          obtain ⟨J,⟨K,rfl⟩,hxK⟩ := mem_iUnion₂.1 h
          exact hn (mem_iUnion₂.2 ⟨K.val,K.property,hxK⟩)
      rw [hSet,← Measure.map_apply M.embedding.measurable
        ((M.embedding.measurableSet_image' mB).diff (MeasurableSet.biUnion hF fun J _ =>
          J.measurableCarrier))]
      exact h0

private theorem sigmaFinite_of_probability_product {X S : Type*}
    [MeasurableSpace X] [MeasurableSpace S] (η : Measure X) (m : Measure S)
    [IsProbabilityMeasure m] [SigmaFinite (η.prod m)] : SigmaFinite η := by
  let a (n : ℕ) (x : X) := m (Prod.mk x ⁻¹' spanningSets (η.prod m) n)
  have ma (n : ℕ) : Measurable (a n) :=
    measurable_measure_prodMk_left (measurableSet_spanningSets (η.prod m) n)
  let C (n : ℕ) := {x : X | (2:ℝ≥0∞)⁻¹ ≤ a n x}
  have oneLt : (2:ℝ≥0∞)⁻¹ < 1 := by norm_num
  refine ⟨⟨⟨C,fun _ => by simp,fun n => ?_,?_⟩⟩⟩
  · have hn0 : (2:ℝ≥0∞)⁻¹ ≠ 0 := by norm_num
    have hnT : (2:ℝ≥0∞)⁻¹ ≠ ∞ := by norm_num
    refine (meas_ge_le_lintegral_div (ma n).aemeasurable hn0 hnT).trans_lt ?_
    have e : (∫⁻ x,a n x ∂η) = (η.prod m) (spanningSets (η.prod m) n) :=
      (Measure.prod_apply (measurableSet_spanningSets (η.prod m) n)).symm
    rw [e]
    exact ENNReal.div_lt_top (measure_spanningSets_lt_top _ n).ne hn0
  · ext x
    refine ⟨fun _ => mem_univ _,fun _ => ?_⟩
    have hp : (⋃ n, Prod.mk x ⁻¹' spanningSets (η.prod m) n) = univ := by
      rw [← preimage_iUnion,iUnion_spanningSets,preimage_univ]
    have hm : Monotone (fun n => Prod.mk x ⁻¹' spanningSets (η.prod m) n) :=
      fun _ _ hn => preimage_mono (monotone_spanningSets _ hn)
    have hi : (⨆ n,a n x) = 1 := (hm.measure_iUnion (μ:=m)).symm.trans (by rw [hp,measure_univ])
    obtain ⟨n,hn⟩ := lt_iSup_iff.1 (hi.symm ▸ oneLt)
    exact mem_iUnion.2 ⟨n, hn.le⟩

theorem LocalSpatialChart.baseLaw_sigmaFinite {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {U : Set G}
    (Q : LocalSpatialChart G X μ U) :
    SigmaFinite (((μ.comap (Subtype.val : Q.carrier→X)).map Q.equiv.symm).fst) := by
  let α := μ.comap (Subtype.val : Q.carrier → X)
  let e : Q.carrier → X := Subtype.val
  have hE : α.map e=μ.restrict Q.carrier := map_comap_subtype_coe Q.measurableCarrier μ
  have hA : SigmaFinite (α.map e) := hE ▸ (inferInstance : SigmaFinite (μ.restrict Q.carrier))
  let _ : SigmaFinite α := SigmaFinite.of_map α measurable_subtype_coe.aemeasurable hA
  let ζ := α.map Q.equiv.symm
  have hS : SigmaFinite ζ := Q.equiv.symm.sigmaFinite_map
  have hS' : SigmaFinite (ζ.fst.prod (fair ℕ)) := Q.independentFair ▸ hS
  exact sigmaFinite_of_probability_product ζ.fst (fair ℕ)

private theorem assemble_local_family {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ] {U : Set G} {B : Set X}
    (H : Set (LocalSpatialChart G X μ U)) (hH : H.Countable)
    (hsub : ∀ J ∈ H, J.carrier⊆B ∧ 0<μ J.carrier ∧ μ J.carrier≠∞)
    (hdis : H.PairwiseDisjoint LocalSpatialChart.carrier)
    (h0 : μ (B \ ⋃ J ∈ H, J.carrier)=0) :
    ∃ Q : LocalSpatialChart G X μ U, Q.carrier⊆B ∧ μ (B\Q.carrier)=0 ∧
      SigmaFinite (((μ.comap (Subtype.val : Q.carrier→X)).map Q.equiv.symm).fst) := by
  let _ := hH.to_subtype
  obtain ⟨Q,_,hQ⟩ := assemble_disjoint_local_spatial_charts μ (fun j : H => j.val)
    (fun i j h => hdis i.property j.property (fun e => h (Subtype.ext e)))
    (fun j => (hsub j.val j.property).2.2)
  refine ⟨Q,?_,?_,LocalSpatialChart.baseLaw_sigmaFinite Q⟩
  · rw [hQ]
    exact iUnion_subset fun j => (hsub j.val j.property).1
  · rw [hQ,iUnion_subtype]
    exact h0

/-- Literal local-chart lemma 14.2.3 in its original merely-Borel
Polish-action presentation, under the printed sigma-finite pairing. -/
theorem printed_local_spatial_chart_sigmaFinite {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] (mAct : Measurable (fun w : G × X => w.1 • w.2))
    (μ : Measure X) [SigmaFinite μ] (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {B : Set X} (mB : MeasurableSet B) (hp : LocalPairingOn (G:=G) μ B)
    {U : Set G} (oU : IsOpen U) (eU : (1 : G) ∈ U) :
    ∃ Q : LocalSpatialChart G X μ U, Q.carrier⊆B ∧ μ (B\Q.carrier)=0 ∧
      SigmaFinite (((μ.comap (Subtype.val : Q.carrier→X)).map Q.equiv.symm).fst) := by
  obtain ⟨H,hH,hsub,hdis,h0⟩ := exists_chart_family_sigmaFinite mAct μ hμ mB hp oU eU
  exact assemble_local_family H hH hsub hdis h0



theorem LocalPairingOn.of_image {G X Y : Type*} [Group G] [TopologicalSpace G]
    [MulAction G X] [MulAction G Y] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {B : Set X} {e : X → Y} (me : MeasurableEmbedding e)
    (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (hp : LocalPairingOn (G:=G) (μ.map e) (e '' B)) : LocalPairingOn (G:=G) μ B := by
  intro D mD hD hF hP V oV eV
  have hM : (μ.map e) (e '' D) = μ D := by rw [me.map_apply,preimage_image_eq _ me.injective]
  obtain ⟨k,hk,C,mC,hC,hsub,hMove,hDis⟩ :=
    hp (e '' D) (me.measurableSet_image' mD) (image_mono hD)
      (hM.symm ▸ hF) (hM.symm ▸ hP) V oV eV
  have hCE : μ (e ⁻¹' C) = (μ.map e) C := (me.map_apply μ C).symm
  refine ⟨k,hk,e ⁻¹' C,me.measurable mC,hCE.symm ▸ hC,?_,?_,?_⟩
  · intro x hx
    exact me.injective.mem_set_image.1 (hsub hx)
  · rintro _ ⟨x,hx,rfl⟩
    apply me.injective.mem_set_image.1
    rw [he]
    exact hMove ⟨e x,hx,rfl⟩
  · apply disjoint_left.2
    rintro _ hz ⟨x,hx,rfl⟩
    apply disjoint_left.1 hDis hz
    exact ⟨e x,hx,(he k x).symm⟩

theorem printed_local_pairing_finiteInvariant {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] (mAct : Measurable (fun w : G × X => w.1 • w.2))
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {B : Set X} (hN : ∀ x ∈ B, ¬ IsOpen (MulAction.stabilizer G x : Set G)) :
    LocalPairingOn (G:=G) μ B := by
  obtain ⟨M⟩ := borel_action_compact_continuous_realization mAct
  let _top := M.topology
  let _meas := @borel M.Space M.topology
  let _borel : BorelSpace M.Space := ⟨rfl⟩
  let _act := M.action
  let _polish := M.polish
  let _cont := M.continuousAction
  let Λ := μ.map M.embed
  let _ : IsFiniteMeasure Λ := Measure.isFiniteMeasure_map μ M.embed
  have hPres' (g : G) : MeasurePreserving (fun y : M.Space => g • y) Λ Λ := by
    have mG : Measurable (fun y : M.Space => g • y) := (continuous_const.smul continuous_id).measurable
    refine ⟨mG,?_⟩
    change (μ.map M.embed).map (fun y => g • y) = μ.map M.embed
    calc
      _ = μ.map ((fun y => g • y) ∘ M.embed) := Measure.map_map mG M.embedding.measurable
      _ = μ.map (M.embed ∘ (fun x : X => g • x)) :=
        congrArg (Measure.map · μ) (funext fun x => (M.equivariant g x).symm)
      _ = _ := by rw [← Measure.map_map M.embedding.measurable (hμ g).measurable,(hμ g).map_eq]
  apply LocalPairingOn.of_image M.embedding M.equivariant
  intro D mD hD _ hDpos V oV eV
  apply finite_invariant_positive_local_pair Λ hPres' mD hDpos _ oV eV
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hD hy
  rw [M.stabilizer_eq]
  exact hN x hx

/-- The second clause: no pairing premise survives for finite
invariant laws on the nonopen-stabilizer portion. -/
theorem printed_local_spatial_chart_finiteInvariant {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] (mAct : Measurable (fun w : G × X => w.1 • w.2))
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {B : Set X} (mB : MeasurableSet B)
    (hN : ∀ x ∈ B, ¬ IsOpen (MulAction.stabilizer G x : Set G))
    {U : Set G} (oU : IsOpen U) (eU : (1 : G) ∈ U) :
    ∃ Q : LocalSpatialChart G X μ U, Q.carrier⊆B ∧ μ (B\Q.carrier)=0 ∧
      SigmaFinite (((μ.comap (Subtype.val : Q.carrier→X)).map Q.equiv.symm).fst) := by
  exact printed_local_spatial_chart_sigmaFinite mAct μ hμ mB
    (printed_local_pairing_finiteInvariant mAct μ hμ hN) oU eU

#print axioms printed_local_pairing_finiteInvariant
#print axioms printed_local_spatial_chart_sigmaFinite
#print axioms printed_local_spatial_chart_finiteInvariant

end InvariantsUniversality.Transport.SpatialCharts
