import Concentration
import MomentAssignment
import InvertibleDiffuseSampler
import PrintedLocallyFiniteModels
import Mathlib.Topology.TietzeExtension
import SharpRepairFrontierMaps
import SharpRepairBandPreservingStep
import MeasureGeometry
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 900000
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def rawGraphTrace (A : Set (X×Y)) (g : X→Y) : Set X := (fun x=>(x,g x)) ⁻¹' A

def rawGraph (g : X→Y) : Set (X×Y) := range (fun x=>(x,g x))

theorem rawGraphMeasurableEmbedding [MeasurableEq Y] {g : X→Y} (hg : Measurable g) :
    MeasurableEmbedding (fun x=>(x,g x)) := by
  refine ⟨fun _ _ h=>congrArg Prod.fst h,measurable_id.prodMk hg,?_⟩
  intro B hB
  have e : (fun x=>(x,g x)) '' B={z : X×Y | z.1∈B ∧ z.2=g z.1} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,rfl⟩
    · rintro ⟨hB',hz⟩
      exact ⟨z.1,hB',Prod.ext rfl hz.symm⟩
  rw [e]
  exact (measurable_fst hB).inter (measurableSet_eq_fun measurable_snd (hg.comp measurable_fst))

theorem rawGraph_map_outerMass [MeasurableEq Y] (μ : Measure X)
    {g : X→Y} (hg : Measurable g) (A : Set (X×Y)) :
    (μ.map fun x=>(x,g x)) A=μ (rawGraphTrace A g) :=
  (rawGraphMeasurableEmbedding hg).map_apply μ A

theorem measured_hull_inter_raw (μ : Measure X) [IsFiniteMeasure μ]
    {T D : Set X} (mD : MeasurableSet D) :
    μ (toMeasurable μ T∩D)=μ (T∩D) := by
  let W := toMeasurable μ T
  have hTW : T⊆W := subset_toMeasurable μ T
  have hdiff : μ (T \ D)≤μ (W \ D) := measure_mono (sdiff_subset_sdiff_left hTW)
  refine le_antisymm ?_ (measure_mono (inter_subset_inter_left _ hTW))
  change μ (W∩D)≤μ (T∩D)
  apply (ENNReal.add_le_add_iff_right (measure_ne_top μ (T \ D))).mp
  calc
    μ (W∩D)+μ (T \ D) ≤ μ (W∩D)+μ (W \ D) := (ENNReal.add_le_add_iff_left (measure_ne_top μ (W∩D))).2 hdiff
    _ = μ W := measure_inter_add_sdiff W mD
    _ = μ T := measure_toMeasurable T
    _ = μ (T∩D)+μ (T \ D) := (measure_inter_add_sdiff T mD).symm

theorem measured_hull_disjoint_raw_zero (μ : Measure X) [IsFiniteMeasure μ]
    {T D : Set X} (mD : MeasurableSet D) (h : Disjoint D T) :
    μ (D∩toMeasurable μ T)=0 := by
  rw [inter_comm,measured_hull_inter_raw μ mD,
    disjoint_iff_inter_eq_empty.mp h.symm,measure_empty]

theorem raw_graph_trace_essential_union_attained [Nonempty Y]
    (μ : Measure X) [IsFiniteMeasure μ] (A : Set (X×Y)) :
    ∃ (g : X→Y) (V : Set X), Measurable g ∧ MeasurableSet V ∧
      (∀ B, MeasurableSet B → μ (B∩rawGraphTrace A g)=μ (B∩V)) ∧
      ∀ k : X→Y, Measurable k → μ (rawGraphTrace A k \ V)=0 := by
  classical
  let I := {g : X→Y // Measurable g}
  let H (g : I) := toMeasurable μ (rawGraphTrace A g.val)
  have mH : ∀ g,MeasurableSet (H g) := fun _=>measurableSet_toMeasurable _ _
  obtain ⟨J,hJ,hcov⟩ := finiteMeasure_countable_essential_cover μ H mH
  let i₀ : I := ⟨fun _=>Classical.arbitrary Y,measurable_const⟩
  let J' := insert i₀ J
  let _ : Countable J' := (hJ.insert i₀).to_subtype
  let _ : Nonempty J' := ⟨⟨i₀,mem_insert i₀ J⟩⟩
  obtain ⟨a,ha⟩ := exists_surjective_nat J'
  let E (n : ℕ) := H (a n).val
  let D (n : ℕ) := disjointed E n
  let V := ⋃ n,D n
  have mE : ∀ n,MeasurableSet (E n) := fun n=>mH (a n).val
  have mD : ∀ n,MeasurableSet (D n) := MeasurableSet.disjointed mE
  have mV : MeasurableSet V := MeasurableSet.iUnion mD
  have he : V=⋃ n,E n := iUnion_disjointed
  have hJ' : (⋃ j : J,H j.val)⊆V := by
    rw [he]
    intro x hx
    obtain ⟨j,hx⟩ := mem_iUnion.mp hx
    obtain ⟨n,hn⟩ := ha ⟨j.val,mem_insert_of_mem _ j.prop⟩
    exact mem_iUnion.mpr ⟨n,by simpa only [E,hn] using hx⟩
  have hHV (k : I) : μ (H k \ V)=0 :=
    measure_mono_null (sdiff_subset_sdiff_right hJ') (hcov k)
  let g (x : X) := if j : ∃ n,x∈D n then (a j.choose).val.val x else i₀.val x
  have hgOn (n : ℕ) {x : X} (hx : x∈D n) : g x=(a n).val.val x := by
    let j : ∃ n,x∈D n := ⟨n,hx⟩
    change (if k : ∃ n,x∈D n then (a k.choose).val.val x else i₀.val x) = _
    rw [dite_eq_left j]
    have hnn : j.choose=n := by
      by_contra hn
      exact (Set.disjoint_left.mp (disjoint_disjointed E hn)) j.choose_spec hx
    rw [hnn]
  have hgOff {x : X} (hx : x∉V) : g x=i₀.val x := by
    apply dite_eq_right
    exact fun ex=>hx (mem_iUnion.mpr ex)
  have hg : Measurable g := by
    intro B hB
    have e : g⁻¹' B=(Vᶜ∩i₀.val⁻¹' B) ∪ ⋃ n,D n∩(a n).val.val⁻¹' B := by
      ext x
      constructor
      · intro hx
        by_cases hxV : x∈V
        · obtain ⟨n,hn⟩ := mem_iUnion.mp hxV
          exact Or.inr (mem_iUnion.mpr ⟨n,hn,by simpa only [mem_preimage,←hgOn n hn] using hx⟩)
        · exact Or.inl ⟨hxV,by simpa only [mem_preimage,←hgOff hxV] using hx⟩
      · rintro (⟨hx,hB'⟩|hx)
        · simpa only [mem_preimage,hgOff hx] using hB'
        · obtain ⟨n,hn,hB'⟩ := mem_iUnion.mp hx
          simpa only [mem_preimage,hgOn n hn] using hB'
    rw [e]
    exact (mV.compl.inter (i₀.prop hB)).union
      (MeasurableSet.iUnion fun n=>(mD n).inter ((a n).val.prop hB))
  let W := H ⟨g,hg⟩
  have mW : MeasurableSet W := mH _
  have hVW : μ (V \ W)=0 := by
    change μ ((⋃ n,D n) \ W)=0
    rw [iUnion_sdiff]
    apply measure_iUnion_null
    intro n
    have dis : Disjoint (D n \ W) (rawGraphTrace A (a n).val.val) := by
      refine Set.disjoint_left.mpr ?_
      intro x hx ht
      have hm : x∈rawGraphTrace A g := by
        change (x,g x)∈A
        rw [hgOn n hx.1]
        exact ht
      exact hx.2 (subset_toMeasurable _ _ hm)
    have hsub : D n \ W ⊆ (D n \ W) ∩ H (a n).val :=
      fun _ h=>⟨h,disjointed_le E n h.1⟩
    exact measure_mono_null hsub (measured_hull_disjoint_raw_zero μ ((mD n).diff mW) dis)
  have hEq : W =ᵐ[μ] V :=
    (ae_le_set.mpr (hHV ⟨g,hg⟩)).antisymm (ae_le_set.mpr hVW)
  refine ⟨g,V,hg,mV,?_,?_⟩
  · intro B mB
    calc
      μ (B ∩ rawGraphTrace A g) = μ (B ∩ W) := by
        rw [inter_comm B,inter_comm B]
        exact (measured_hull_inter_raw μ mB).symm
      _ = μ (B ∩ V) := measure_congr (EventuallyEqSet.inter EventuallyEqSet.rfl hEq)
  · intro k hk
    exact measure_mono_null (sdiff_subset_sdiff_left (subset_toMeasurable μ _)) (hHV ⟨k,hk⟩)

#print axioms raw_graph_trace_essential_union_attained
#print axioms rawGraph_map_outerMass
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter Function MeasurableSpace
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureExtensions
noncomputable section
set_option maxHeartbeats 900000
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def rawGraphBand (f : X→Y) : Set (Measure (X×Y)) := {θ | θ (rawGraph f)=θ univ}

def rawGraphFamily (μ : Measure X) (f : X→Y) : Set (Measure (X×Y)) :=
  FixedMarginalLifts Prod.fst μ (rawGraphBand f)

theorem rawGraphBand_iff_null_avoidance (f : X→Y) (θ : Measure (X×Y)) [IsFiniteMeasure θ] :
    θ∈rawGraphBand f ↔ ∀ C : Set (X×Y),MeasurableSet C→Disjoint C (rawGraph f)→θ C=0 := by
  let W := toMeasurable θ (rawGraph f)
  have mW : MeasurableSet W := measurableSet_toMeasurable _ _
  change θ (rawGraph f)=θ univ ↔ _
  constructor
  · intro h C mC hC
    have hwhole : θ W=θ univ := (measure_toMeasurable _).trans h
    have hc : θ Wᶜ=0 := by rw [measure_compl mW (measure_ne_top _ _),hwhole,tsub_self]
    have hz : θ (C∩W)=0 := measured_hull_disjoint_raw_zero θ mC hC
    have hd : θ (C \ W)=0 := measure_mono_null (fun _ hz=>hz.2) hc
    rw [←measure_inter_add_sdiff C mW,hz,hd,zero_add]
  · intro h
    have hz : θ Wᶜ=0 := h _ mW.compl (disjoint_left.mpr fun x hx hx' =>
      hx (subset_toMeasurable _ _ hx'))
    have hf : θ W=θ univ := by rw [←measure_add_measure_compl mW,hz,add_zero]
    exact (measure_toMeasurable _).symm.trans hf

theorem rawGraphBand_ac_closed (f : X→Y) {θ ρ : Measure (X×Y)} [IsFiniteMeasure θ] [IsFiniteMeasure ρ]
    (hρ : ρ∈rawGraphBand f) (h : θ≪ρ) : θ∈rawGraphBand f := by
  rw [rawGraphBand_iff_null_avoidance] at hρ ⊢
  intro C mC hC
  exact h (hρ C mC hC)

theorem rawGraphEventTrace_iff_borel_graph [StandardBorelSpace Y] [Nonempty Y]
    (θ : Measure (X×Y)) :
    EventTrace Prod.fst θ ↔ ∃ g : X→Y, Measurable g ∧
      θ=((θ.map Prod.fst).map fun x=>(x,g x)) := by
  constructor
  · intro ht
    let q := mapNatBool Y
    have mq : Measurable q := measurable_mapNatBool Y
    let E (n : ℕ) : Set (X×Y) := {z | q z.2 n=true}
    have mE (n : ℕ) : MeasurableSet (E n) :=
      measurableSet_eq_fun (((measurable_pi_apply n).comp mq).comp measurable_snd) measurable_const
    choose D mD hD using fun n=>ht (E n) (mE n)
    classical
    let v (x : X) (n : ℕ) : Bool := decide (x∈D n)
    have mv : Measurable v := by
      rw [measurable_pi_iff]
      intro n
      apply measurable_to_bool
      have e : (fun x=>v x n) ⁻¹' {true}=D n := by
        ext x
        simp [v]
      rw [e]
      exact mD n
    let emb := mq.measurableEmbedding (injective_mapNatBool Y)
    let g : X→Y := emb.invFun ∘ v
    have mg : Measurable g := emb.measurable_invFun.comp mv
    have hv : ∀ᵐ z∂θ,q z.2=v z.1 := by
      apply Eventually.mono (ae_all_iff.mpr hD)
      intro z hz
      funext n
      have e : q z.2 n=true ↔ z.1∈D n := Iff.of_eq (hz n)
      simp only [v]
      cases h : q z.2 n
      · have hn : z.1∉D n := fun hh=>by simpa [h] using e.mpr hh
        simp [hn]
      · have hh : z.1∈D n := e.mp h
        simp [hh]
    have hh : (fun z : X×Y=>(z.1,g z.1)) =ᵐ[θ] id := by
      filter_upwards [hv] with z hz
      refine Prod.ext rfl ?_
      simpa only [g,comp_apply,←hz,id_eq] using emb.leftInverse_invFun z.2
    refine ⟨g,mg,?_⟩
    have m : Measurable (fun x : X=>(x,g x)) := measurable_id.prodMk mg
    rw [Measure.map_map m measurable_fst]
    exact (Measure.map_congr hh).trans (Measure.map_id (μ:=θ)) |>.symm
  · rintro ⟨g,mg,e⟩ A mA
    let v := fun x=>(x,g x)
    have mv : Measurable v := measurable_id.prodMk mg
    let D := v⁻¹' A
    have mD : MeasurableSet D := mv mA
    have mH : MeasurableSet {z : X×Y | z.2=g z.1} :=
      measurableSet_eq_fun measurable_snd (mg.comp measurable_fst)
    have hH : ∀ᵐ z∂θ,z.2=g z.1 := by
      rw [e]
      exact (ae_map_iff mv.aemeasurable mH).2 (.of_forall fun _=>rfl)
    refine ⟨D,mD,?_⟩
    filter_upwards [hH] with z hz
    have h : v z.1=z := Prod.ext rfl hz.symm
    exact propext (by change z∈A ↔ v z.1∈A; rw [h])

theorem rawGraphFamily_extreme_is_borel_selector [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X→Y) (θ : Measure (X×Y))
    (hθ : θ∈rawGraphFamily μ f) :
    AffineExtremeLift (rawGraphFamily μ f) θ ↔
    ∃ g : X→Y, Measurable g ∧ θ=(μ.map fun x=>(x,g x)) ∧
      μ {x | g x=f x}=μ univ := by
  have hmap := hθ.2
  have hU := congrArg (fun ν : Measure X=>ν univ) hmap
  change (θ.map Prod.fst) univ=μ univ at hU
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at hU
  let _ : IsFiniteMeasure θ := ⟨hU ▸ measure_lt_top μ univ⟩
  have H := fixedMarginalLifts_affineExtreme_iff_eventTrace Prod.fst measurable_fst
    μ (rawGraphBand f) θ hmap
    (fun {_} hfin h=>by let _ := hfin; exact rawGraphBand_ac_closed f hθ.1 h)
  change AffineExtremeLift (FixedMarginalLifts Prod.fst μ (rawGraphBand f)) θ ↔ _
  rw [H,rawGraphEventTrace_iff_borel_graph,hmap]
  constructor
  · rintro ⟨g,mg,he⟩
    refine ⟨g,mg,he,?_⟩
    have e : rawGraphTrace (rawGraph f) g={x | g x=f x} := by
      ext x
      constructor
      · rintro ⟨y,eq⟩
        have ey : y=x := congrArg Prod.fst eq
        subst y
        exact (congrArg Prod.snd eq).symm
      · exact fun h=>⟨x,Prod.ext rfl h.symm⟩
    have h := hθ.1
    change θ (rawGraph f)=θ univ at h
    have m : Measurable (fun x : X=>(x,g x)) := measurable_id.prodMk mg
    rwa [he,rawGraph_map_outerMass μ mg,e,Measure.map_apply m MeasurableSet.univ,preimage_univ] at h
  · rintro ⟨g,mg,h,_⟩
    exact ⟨g,mg,h⟩

#print axioms rawGraphBand_iff_null_avoidance
#print axioms rawGraphFamily_extreme_is_borel_selector
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter Function
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureExtensions
noncomputable section
set_option maxHeartbeats 1200000
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def rawCountableSections (A : Set (X×Y)) : Prop := ∀ x, (Prod.mk x ⁻¹' A).Countable

def rawGraphAllJointNull (μ : Measure X) (Y : Type*) [MeasurableSpace Y] : Prop :=
  ∀ A : Set (X×Y), rawCountableSections A →
    (∀ g : X→Y, Measurable g → μ (rawGraphTrace A g)=0) →
      ∀ θ : Measure (X×Y), θ.map Prod.fst=μ → θ A=0

theorem rawGraphTrace_local_Hall [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsFiniteMeasure μ] (hGN : rawGraphAllJointNull μ Y)
    (A : Set (X×Y)) (hA : rawCountableSections A) :
    ∃ (g : X→Y) (V : Set X), Measurable g ∧ MeasurableSet V ∧
      (∀ B,MeasurableSet B → μ (B∩rawGraphTrace A g)=μ (B∩V)) ∧
      (∀ θ : Measure (X×Y), θ.map Prod.fst=μ →
        ∀ B,MeasurableSet B → θ (A∩Prod.fst⁻¹' B)≤μ (B∩V)) := by
  obtain ⟨g,V,mg,mV,he,hmax⟩ := raw_graph_trace_essential_union_attained μ A
  refine ⟨g,V,mg,mV,he,?_⟩
  intro θ hθ B mB
  let H := A \ Prod.fst⁻¹' V
  have hHN : rawCountableSections H := fun x=>(hA x).mono (preimage_mono sdiff_subset)
  have hRaw (g₀ : X→Y) (mg₀ : Measurable g₀) : μ (rawGraphTrace H g₀)=0 := by
    change μ (rawGraphTrace A g₀ \ V)=0
    exact hmax _ mg₀
  have hz := hGN H hHN hRaw θ hθ
  have hs : A∩Prod.fst⁻¹' B⊆Prod.fst⁻¹' (B∩V) ∪ H := by
    intro z hz'
    by_cases hv : z.1∈V
    · exact Or.inl ⟨hz'.2,hv⟩
    · exact Or.inr ⟨hz'.1,hv⟩
  exact (measure_mono hs).trans ((measure_union_le _ _).trans_eq (by
    rw [hz,add_zero,←Measure.map_apply measurable_fst (mB.inter mV),hθ]))

theorem raw_graph_law_actual_membership [MeasurableEq Y] (μ : Measure X) (f g : X→Y)
    (mg : Measurable g) :
    (μ.map fun x=>(x,g x))∈rawGraphFamily μ f ↔ μ {x | g x=f x}=μ univ := by
  have m : Measurable (fun x : X=>(x,g x)) := measurable_id.prodMk mg
  have hMarg : (μ.map fun x=>(x,g x)).map Prod.fst=μ := by
    rw [Measure.map_map measurable_fst m]
    exact Measure.map_id
  have e : rawGraphTrace (rawGraph f) g={x | g x=f x} := by
    ext x
    constructor
    · rintro ⟨y,eq⟩
      have h : y=x := congrArg Prod.fst eq
      subst y
      exact (congrArg Prod.snd eq).symm
    · exact fun h=>⟨x,Prod.ext rfl h.symm⟩
  change ((μ.map fun x=>(x,g x)) (rawGraph f)=(μ.map fun x=>(x,g x)) univ ∧ _) ↔ _
  rw [rawGraph_map_outerMass μ mg,e,hMarg,Measure.map_apply m MeasurableSet.univ,preimage_univ]
  exact ⟨fun h=>h.1,fun h=>⟨h,rfl⟩⟩

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem rawGraph_sections (f : X→Y) (C : Set (X×Y)) :
    rawCountableSections (rawGraph f∩C) := by
  intro x
  apply (Set.countable_singleton (f x)).mono
  intro y hy
  obtain ⟨w,hw⟩ := hy.1
  have he : w=x := congrArg Prod.fst hw
  subst w
  exact (congrArg Prod.snd hw).symm

theorem raw_graph_full_inter_event (f : X→Y) (θ : Measure (X×Y)) [IsFiniteMeasure θ]
    (hθ : θ∈rawGraphBand f) {C : Set (X×Y)} (mC : MeasurableSet C) :
    θ (rawGraph f∩C)=θ C := by
  let W := toMeasurable θ (rawGraph f)
  have mW : MeasurableSet W := measurableSet_toMeasurable _ _
  have hz : θ (C\W)=0 := (rawGraphBand_iff_null_avoidance f θ).mp hθ _ (mC.diff mW)
    (Set.disjoint_left.mpr fun x hx hy=>hx.2 (subset_toMeasurable _ _ hy))
  calc
    θ (rawGraph f∩C)=θ (W∩C) := (measured_hull_inter_raw θ mC).symm
    _ = θ C := by
      rw [inter_comm,←measure_inter_add_sdiff C mW,hz,add_zero]

/-- GN gives one physical Borel selector maximizing all original regional
tests of the event, with no assumed selector for the arbitrary raw graph. -/
theorem rawGraphFamily_GN_maximizing_extreme [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X→Y) (hGN : rawGraphAllJointNull μ Y)
    (hF : (rawGraphFamily μ f).Nonempty) (C : Set (X×Y)) (mC : MeasurableSet C) :
    ∃ (g : X→Y) (V : Set X), Measurable g ∧ MeasurableSet V ∧
      (μ.map fun x=>(x,g x))∈rawGraphFamily μ f ∧
      AffineExtremeLift (rawGraphFamily μ f) (μ.map fun x=>(x,g x)) ∧
      (∀ B, MeasurableSet B →
        (μ.map fun x=>(x,g x)) (C∩Prod.fst⁻¹' B)=μ (B∩V)) ∧
      ∀ θ∈rawGraphFamily μ f,∀ B, MeasurableSet B →
        θ (C∩Prod.fst⁻¹' B)≤μ (B∩V) := by
  have finite {θ : Measure (X×Y)} (hθ : θ∈rawGraphFamily μ f) : IsFiniteMeasure θ := by
    have eq := congrArg (fun ν : Measure X=>ν univ) hθ.2
    change (θ.map Prod.fst) univ=μ univ at eq
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at eq
    exact ⟨eq ▸ measure_lt_top μ univ⟩
  obtain ⟨θ₀,hθ₀⟩ := hF
  let _ := finite hθ₀
  obtain ⟨g₀,V₀,mg₀,mV₀,e₀,h₀⟩ := rawGraphTrace_local_Hall μ hGN (rawGraph f∩univ)
    (rawGraph_sections f univ)
  have hV₀ : μ univ=μ V₀ := by
    have htop := h₀ θ₀ hθ₀.2 univ MeasurableSet.univ
    have hM := congrArg (fun τ : Measure X=>τ univ) hθ₀.2
    change (θ₀.map Prod.fst) univ=μ univ at hM
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at hM
    have hraw : θ₀ (rawGraph f)=θ₀ univ := hθ₀.1
    have htop' : μ univ≤μ V₀ := by
      simpa only [preimage_univ,inter_univ,univ_inter,hraw,hM] using htop
    exact le_antisymm htop' (measure_mono (subset_univ V₀))
  have ho (g : X→Y) :
      rawGraphTrace (rawGraph f) g={x | g x=f x} := by
    ext x
    constructor
    · rintro ⟨y,eq⟩
      have h : y=x := congrArg Prod.fst eq
      subst y
      exact (congrArg Prod.snd eq).symm
    · exact fun h=>⟨x,Prod.ext rfl h.symm⟩
  have hf₀ : μ {x | g₀ x=f x}=μ univ := by
    simpa only [univ_inter,inter_univ,ho,←hV₀] using e₀ univ MeasurableSet.univ
  obtain ⟨g,V,mg,mV,he,hupper⟩ := rawGraphTrace_local_Hall μ hGN (rawGraph f∩C)
    (rawGraph_sections f C)
  classical
  let T : Set X := {x | g x=f x}
  let T₀ : Set X := {x | g₀ x=f x}
  let F : Set X := (fun x=>(x,g x))⁻¹' C
  have mF : MeasurableSet F := (measurable_id.prodMk mg) mC
  have hTrace : rawGraphTrace (rawGraph f∩C) g=T∩F := by
    change rawGraphTrace (rawGraph f) g∩F=_
    rw [ho]
  have hVF : μ (V\F)=0 := by
    have h := he Fᶜ mF.compl
    rw [hTrace] at h
    have ez : Fᶜ ∩ (T∩F)=∅ := by ext x; simp; tauto
    rw [ez,measure_empty,inter_comm] at h
    exact h.symm
  let k := V.piecewise g g₀
  have mk : Measurable k := mg.piecewise mV mg₀
  have hIn {x : X} (hx : x∈V) : k x=g x := piecewise_eq_of_mem _ _ _ hx
  have hOut {x : X} (hx : x∉V) : k x=g₀ x := piecewise_eq_of_notMem _ _ _ hx
  let D : Set X := {x | k x=f x}
  have hDV : D∩V=T∩V := by
    ext x
    constructor
    · intro h
      exact ⟨(hIn h.2).symm.trans h.1,h.2⟩
    · intro h
      exact ⟨(hIn h.2).trans h.1,h.2⟩
  have hDout : D\V=T₀\V := by
    ext x
    constructor
    · intro h
      exact ⟨(hOut h.2).symm.trans h.1,h.2⟩
    · intro h
      exact ⟨(hOut h.2).trans h.1,h.2⟩
  have ht : μ (T∩V)=μ V := by
    have h := he V mV
    rw [hTrace,inter_self] at h
    exact le_antisymm (measure_mono inter_subset_right) (h.symm.trans_le
      (measure_mono fun _ hx=>⟨hx.2.1,hx.1⟩))
  have hto : μ (T₀\V)=μ (Vᶜ) := by
    have h := measured_hull_inter_raw μ (T:=T₀) mV.compl
    have hW : μ (toMeasurable μ T₀)ᶜ=0 := by
      rw [measure_compl (measurableSet_toMeasurable _ _) (measure_ne_top _ _),
        measure_toMeasurable,hf₀,tsub_self]
    have hrem : μ (Vᶜ \ toMeasurable μ T₀)=0 := measure_mono_null (fun _ hz=>hz.2) hW
    change μ (T₀∩Vᶜ)=μ (Vᶜ)
    rw [←measure_inter_add_sdiff Vᶜ (measurableSet_toMeasurable μ T₀),hrem,add_zero,inter_comm Vᶜ,h]
  have hFull : μ D=μ univ := by
    rw [←measure_inter_add_sdiff D mV,hDV,hDout,ht,hto,measure_add_measure_compl mV]
  let K := μ.map fun x=>(x,k x)
  have hK : K∈rawGraphFamily μ f := (raw_graph_law_actual_membership μ f k mk).2 hFull
  refine ⟨k,V,mk,mV,hK,?_,?_,?_⟩
  · exact (rawGraphFamily_extreme_is_borel_selector μ f K hK).2 ⟨k,mk,rfl,hFull⟩
  · intro B mB
    rw [rawGraph_map_outerMass μ mk]
    let R : Set X := rawGraphTrace (C∩Prod.fst⁻¹' B) k
    have eR : R∩V=(B∩V)∩F := by
      ext x
      constructor
      · rintro ⟨⟨hx,hB'⟩,hxV⟩
        change (x,k x)∈C at hx
        rw [hIn hxV] at hx
        exact ⟨⟨hB',hxV⟩,hx⟩
      · rintro ⟨⟨hB',hxV⟩,hx⟩
        refine ⟨⟨?_,hB'⟩,hxV⟩
        change (x,k x)∈C
        rwa [hIn hxV]
    have hu : μ R≤μ (B∩V) := by
      have h := hupper K hK.2 B mB
      rw [inter_assoc,raw_graph_full_inter_event f K hK.1 (mC.inter (measurable_fst mB)),
        rawGraph_map_outerMass μ mk] at h
      exact h
    have hl : μ (B∩V)≤μ R := by
      have hs : (B∩V)\F⊆V\F := fun _ hx=>⟨hx.1.2,hx.2⟩
      have hn : μ ((B∩V)\F)=0 := measure_mono_null hs hVF
      rw [←measure_inter_add_sdiff (B∩V) mF,hn,add_zero,←eR]
      exact measure_mono inter_subset_left
    exact le_antisymm hu hl
  · intro θ hθ B mB
    let _ := finite hθ
    have h := hupper θ hθ.2 B mB
    have e : (rawGraph f∩C)∩Prod.fst⁻¹' B=rawGraph f∩(C∩Prod.fst⁻¹' B) :=
      inter_assoc _ _ _
    rwa [e,raw_graph_full_inter_event f θ hθ.1 (mC.inter (measurable_fst mB))] at h

#print axioms rawGraphTrace_local_Hall
#print axioms rawGraphFamily_GN_maximizing_extreme
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory ProbabilityTheory Set Filter Function
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SharpRepair
open scoped ENNReal ProbabilityTheory
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 1350000

def rawProductGraphNull (m₀ : Measure ℝ) : Prop :=
  ∀ A : Set (ℝ×ℝ), (∀ x, (Prod.mk x ⁻¹' A).Subsingleton) →
    (∀ f : ℝ→ℝ,Measurable f→m₀ (rawGraphTrace A f)=0) → (m₀.prod m₀) A=0

theorem rawProductGraphNull_countable {m₀ : Measure ℝ} (h : rawProductGraphNull m₀)
    {A : Set (ℝ×ℝ)} (hA : rawCountableSections A)
    (hZero : ∀ f : ℝ→ℝ,Measurable f→m₀ (rawGraphTrace A f)=0) :
    (m₀.prod m₀) A=0 := by
  classical
  have H (x : ℝ) : Nonempty (↥(Prod.mk x ⁻¹' A) ↪ ℕ) := by
    let _ := (hA x).to_subtype
    obtain ⟨f,hf⟩ := Countable.exists_injective_nat ↥(Prod.mk x ⁻¹' A)
    exact ⟨⟨f,hf⟩⟩
  let t (x : ℝ) := Classical.choice (H x)
  let B (n : ℕ) : Set (ℝ×ℝ) := {z | ∃ hz : z∈A,t z.1 ⟨z.2,hz⟩=n}
  have e : A=⋃ n,B n := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨_,hz,rfl⟩
    · intro hz
      obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      rcases hn with ⟨hn,_⟩
      exact hn
  have hB (n : ℕ) : (m₀.prod m₀) (B n)=0 := by
    apply h (B n) ?_ ?_
    · intro x y hy z hz
      obtain ⟨a,ha⟩ := hy
      obtain ⟨b,hb⟩ := hz
      exact congrArg Subtype.val ((t x).injective (ha.trans hb.symm))
    · intro f mf
      apply measure_mono_null ?_ (hZero f mf)
      intro x hx
      rcases hx with ⟨h',_⟩
      exact h'
  rw [e]
  exact measure_iUnion_null hB

def realConditionalKernel (θ : Measure (ℝ×ℝ)) : Kernel ℝ ℝ :=
  ⟨conditionalReal θ,measurable_conditionalReal θ⟩

instance realConditionalKernel_markov (θ : Measure (ℝ×ℝ)) : IsMarkovKernel (realConditionalKernel θ) :=
  ⟨fun a=>conditionalReal_isProbability θ a⟩

theorem realConditionalKernel_compProd (θ : Measure (ℝ×ℝ)) [IsFiniteMeasure θ] :
    θ.fst ⊗ₘ realConditionalKernel θ=θ := by
  apply Measure.ext_prod
  intro B D mB mD
  rw [Measure.compProd_apply_prod mB mD]
  exact conditionalReal_rect θ mB mD

def rationalConditionalRow (θ : Measure (ℝ×ℝ)) (q : ℚ) (x : ℝ) : ℝ :=
  quantile (cdf θ) (x,(q:ℝ))

theorem measurable_rationalConditionalRow (θ : Measure (ℝ×ℝ)) (q : ℚ) :
    Measurable (rationalConditionalRow θ q) :=
  (measurable_cdf_quantile θ).comp (measurable_id.prodMk measurable_const)

theorem realConditional_atom_in_rational_rows (θ : Measure (ℝ×ℝ)) {x y : ℝ}
    (h : 0<conditionalReal θ x {y}) : ∃ q : ℚ,rationalConditionalRow θ q x=y := by
  let K := fun u : ℝ=>quantile (cdf θ) (x,u)
  have mK : Measurable K := (measurable_cdf_quantile θ).comp measurable_prodMk_left
  let P : Set ℝ := K⁻¹' {y}∩Ioo 0 1
  have hP : 0<volume P := by
    rw [←uniformReal_map_quantile θ x,Measure.map_apply mK (MeasurableSet.singleton y)] at h
    unfold uniformReal at h
    rw [Measure.restrict_apply (mK (MeasurableSet.singleton y))] at h
    exact h
  have hN : ¬P.Subsingleton := fun hS=>(not_lt_of_ge
    (le_of_eq (hS.countable.measure_zero volume))) hP
  have hp : ∃ p∈P,∃ r∈P,p<r := by
    by_contra! H
    exact hN (fun p mp r mr=>le_antisymm (H r mr p mp) (H p mp r mr))
  obtain ⟨p,mp,r,mr,hpr⟩ := hp
  obtain ⟨q,hpq,hqr⟩ := exists_rat_btwn hpr
  refine ⟨q,?_⟩
  have mono : MonotoneOn K (Ioo 0 1) := by
    intro a ma b mb hab
    exact (quantile_le_iff _ x ma (cdf_top _ _) (cdf_bot _ _) _).2
      (hab.trans ((quantile_le_iff _ x mb (cdf_top _ _) (cdf_bot _ _) _).1 le_rfl))
  have hq : (q:ℝ)∈Ioo 0 1 := ⟨mp.2.1.trans hpq,hqr.trans mr.2.2⟩
  have hp' : K p=y := mp.1
  have hr' : K r=y := mr.1
  exact le_antisymm ((mono hq mr.2 hqr.le).trans_eq hr')
    (hp'.symm.trans_le (mono mp.2 hq hpq.le))

theorem rawGraph_trace_null_on_borel_graph (μ : Measure ℝ) (A : Set (ℝ×ℝ))
    (hZero : ∀ g : ℝ→ℝ,Measurable g→μ (rawGraphTrace A g)=0)
    (θ : Measure (ℝ×ℝ)) (hθ : θ.fst=μ) {g : ℝ→ℝ} (mg : Measurable g) :
    θ (A∩rawGraph g)=0 := by
  have hs : A∩rawGraph g⊆Prod.fst⁻¹' (rawGraphTrace A g) := by
    rintro z ⟨hz,⟨x,rfl⟩⟩
    exact hz
  exact measure_mono_null hs (by
    apply nonpos_iff_eq_zero.mp
    calc
      θ (Prod.fst⁻¹' (rawGraphTrace A g)) ≤ θ.map Prod.fst (rawGraphTrace A g) :=
        Measure.le_map_apply measurable_fst.aemeasurable _
      _ = 0 := by change θ.fst (rawGraphTrace A g)=_; rw [hθ,hZero g mg])

theorem rawGraph_diffuse_remainder (θ : Measure (ℝ×ℝ)) [IsFiniteMeasure θ] :
    let G := ⋃ q : ℚ,rawGraph (rationalConditionalRow θ q)
    let R := θ.restrict Gᶜ
    ∀ᵐ x ∂R.fst, NullSingletonClass (conditionalReal R x) := by
  let G := ⋃ q : ℚ,rawGraph (rationalConditionalRow θ q)
  let R := θ.restrict Gᶜ
  change ∀ᵐ x ∂R.fst, NullSingletonClass (conditionalReal R x)
  have mg (q : ℚ) : MeasurableSet (rawGraph (rationalConditionalRow θ q)) :=
    (rawGraphMeasurableEmbedding (measurable_rationalConditionalRow θ q)).measurableSet_range
  have mG : MeasurableSet G := MeasurableSet.iUnion mg
  let J := realConditionalKernel R
  let K := realConditionalKernel θ
  have hAC : ∀ᵐ x ∂R.fst,J x≪K x := by
    apply markov_kernel_ac_of_pair R.fst θ.fst J K
    change (R.fst ⊗ₘ realConditionalKernel R)≪(θ.fst ⊗ₘ realConditionalKernel θ)
    rw [realConditionalKernel_compProd,realConditionalKernel_compProd]
    exact Measure.restrict_le_self.absolutelyContinuous
  have hC : ∀ᵐ x ∂R.fst, ∀ᵐ y∂J x,(x,y)∉G := by
    have hr : ∀ᵐ z∂(R.fst ⊗ₘ J),z∉G := by
      change ∀ᵐ z∂(R.fst ⊗ₘ realConditionalKernel R),z∉G
      rw [realConditionalKernel_compProd]
      exact ae_restrict_mem mG.compl
    exact Measure.ae_ae_of_ae_compProd hr
  filter_upwards [hAC,hC] with x hac hs
  refine ⟨fun y=>?_⟩
  by_cases hy : (x,y)∈G
  · change J x {y}=0
    exact measure_mono_null (Set.singleton_subset_iff.mpr (show y∈{z : ℝ | ¬ (x,z)∉G} from not_not_intro hy)) (ae_iff.mp hs)
  · apply hac
    by_contra hn
    obtain ⟨q,hq⟩ := realConditional_atom_in_rational_rows θ (pos_iff_ne_zero.mpr hn)
    exact hy (mem_iUnion.mpr ⟨q,x,Prod.ext rfl hq⟩)

#print axioms rawProductGraphNull_countable
#print axioms rawGraph_diffuse_remainder
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory ProbabilityTheory Set Filter Function
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open scoped ENNReal ProbabilityTheory
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 1350000

theorem rawProductGraphNull_all_joint
    (h : rawProductGraphNull uniformReal) : rawGraphAllJointNull uniformReal ℝ := by
  intro A hA hT θ hθ
  change θ.fst=uniformReal at hθ
  let _ : IsFiniteMeasure θ := ⟨by rw [←Measure.fst_univ,hθ,measure_univ]; exact ENNReal.one_lt_top⟩
  let G := ⋃ q : ℚ, rawGraph (rationalConditionalRow θ q)
  let R := θ.restrict Gᶜ
  have mG : MeasurableSet G := MeasurableSet.iUnion (fun q=>
    (rawGraphMeasurableEmbedding (measurable_rationalConditionalRow θ q)).measurableSet_range)
  have hAtom : θ (A∩G)=0 := by
    have e : A∩G=⋃q : ℚ,A∩rawGraph (rationalConditionalRow θ q) := inter_iUnion _ _
    rw [e]
    exact measure_iUnion_null (fun q=>
      rawGraph_trace_null_on_borel_graph uniformReal A hT θ hθ (measurable_rationalConditionalRow θ q))
  have hd : ∀ᵐ x∂R.fst,NullSingletonClass (conditionalReal R x) := rawGraph_diffuse_remainder θ
  let P := R.fst.prod uniformReal
  let read := readReal R
  let write := writeReal R
  obtain ⟨hr,hw,hp,hy⟩ := real_chart_two_sided R hd
  let U : Set (ℝ×ℝ) := {z | read (write z)=z}
  have mU : MeasurableSet U := measurableSet_eq_fun (hr.measurable.comp hw.measurable) measurable_id
  let Ap := write⁻¹' A∩U
  have hCount : rawCountableSections Ap := by
    intro x
    let f (u : ℝ) := (write (x,u)).2
    have hm : MapsTo f (Prod.mk x⁻¹' Ap) (Prod.mk x⁻¹' A) := by
      intro u hu
      exact hu.1
    have hi : InjOn f (Prod.mk x⁻¹' Ap) := by
      intro u hu v hv huv
      have hWP' : write (x,u)=write (x,v) := Prod.ext rfl huv
      have hu' : read (write (x,u))=(x,u) := hu.2
      have hv' : read (write (x,v))=(x,v) := hv.2
      exact congrArg Prod.snd (hu'.symm.trans ((congrArg read hWP').trans hv'))
    exact hm.countable_of_injOn hi (hA x)
  have hNull (g : ℝ→ℝ) (mg : Measurable g) : uniformReal (rawGraphTrace Ap g)=0 := by
    let k (x : ℝ) := (write (x,g x)).2
    have mk : Measurable k :=
      measurable_snd.comp (hw.measurable.comp (measurable_id.prodMk mg))
    apply measure_mono_null ?_ (hT k mk)
    intro x hx
    exact hx.1
  have hMP : P≤uniformReal.prod uniformReal := by
    apply Measure.prod_mono ?_ le_rfl
    rw [←hθ]
    exact Measure.fst_mono Measure.restrict_le_self
  have hPN : P Ap=0 := hMP.absolutelyContinuous (rawProductGraphNull_countable h hCount hNull)
  let M := toMeasurable P Ap
  have mM : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM : P M=0 := (measure_toMeasurable _).trans hPN
  let bad : Set (ℝ×ℝ) := {z | write (read z)≠z}
  have hBad : R bad=0 := ae_iff.mp hy
  have hread : R (read⁻¹' M)=0 := by
    rw [←Measure.map_apply hr.measurable mM,hr.map_eq]
    exact hM
  have hRA : R A=0 := by
    apply measure_mono_null (t:=read⁻¹' M ∪ bad) ?_ (measure_union_null hread hBad)
    intro z hz
    by_cases hbad : z∈bad
    · exact Or.inr hbad
    · apply Or.inl
      have he : write (read z)=z := by simpa only [bad,mem_ofPred_eq,not_not] using hbad
      have hAp : read z∈Ap := ⟨by change write (read z)∈A; rw [he]; exact hz,by
        change read (write (read z))=read z
        rw [he]⟩
      exact subset_toMeasurable _ _ hAp
  have e := Measure.restrict_add_restrict_compl (μ:=θ) mG
  rw [←e,Measure.add_apply,Measure.restrict_apply' mG,hAtom,zero_add]
  exact hRA

/-- Coding changes only the second coordinate. The original arbitrary
relation is represented exactly and no Borel regularity is imposed on it. -/
theorem rawGraphAllJointNull_other_standardBorel {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) (h : rawGraphAllJointNull μ ℝ) :
    rawGraphAllJointNull μ Y := by
  intro A hCount hT θ ht
  let e := embeddingReal Y
  have me : MeasurableEmbedding e := measurableEmbedding_embeddingReal Y
  let E (z : X×Y) := (z.1,e z.2)
  let Z := E '' A
  have mE : Measurable E := measurable_fst.prodMk (me.measurable.comp measurable_snd)
  have iE : Injective E := fun p q hp=>Prod.ext (congrArg (fun z : X×ℝ=>z.1) hp) (me.injective (congrArg (fun z : X×ℝ=>z.2) hp))
  have EMB : MeasurableEmbedding E := by
    refine ⟨iE,mE,?_⟩
    intro B mB
    have h : E '' B={p : X×ℝ | p.2∈range e ∧ (p.1,me.invFun p.2)∈B} := by
      ext p
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨⟨z.2,rfl⟩,by change (z.1,me.invFun (e z.2))∈B; rwa [me.leftInverse_invFun]⟩
      · rintro ⟨⟨y,hy⟩,hz⟩
        refine ⟨(p.1,y),?_,Prod.ext rfl hy⟩
        change (p.1,me.invFun p.2)∈B at hz
        rwa [←hy,me.leftInverse_invFun] at hz
    rw [h]
    exact (measurable_snd me.measurableSet_range).inter
      ((measurable_fst.prodMk (me.measurable_invFun.comp measurable_snd)) mB)
  have hZ : rawCountableSections Z := by
    intro x
    apply ((hCount x).image e).mono
    intro y hy
    obtain ⟨p,hp,hyp⟩ := hy
    have hx : p.1=x := congrArg Prod.fst hyp
    exact ⟨p.2,by change (x,p.2)∈A; simpa only [←hx,Prod.eta] using hp,
      congrArg Prod.snd hyp⟩
  have hz (g : X→ℝ) (mg : Measurable g) : μ (rawGraphTrace Z g)=0 := by
    apply measure_mono_null ?_ (hT (me.invFun ∘ g) (me.measurable_invFun.comp mg))
    intro x hx
    obtain ⟨p,hp,hxp⟩ := hx
    have he : p.1=x := congrArg Prod.fst hxp
    have he' : e p.2=g x := congrArg Prod.snd hxp
    change (x,me.invFun (g x))∈A
    have hpair : (x,me.invFun (g x))=p := Prod.ext he.symm (by rw [←he',me.leftInverse_invFun])
    rwa [hpair]
  have hμ : (θ.map E).map Prod.fst=μ := by
    rw [Measure.map_map measurable_fst mE]
    exact ht
  have hh := h Z hZ hz (θ.map E) hμ
  rw [EMB.map_apply θ Z,show E⁻¹' Z=A from iE.preimage_image A] at hh
  exact hh

#print axioms rawGraphAllJointNull_other_standardBorel

#print axioms rawProductGraphNull_all_joint
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory ProbabilityTheory Set Filter Function
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal ProbabilityTheory
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 1000000

def ratTranslationSetoid : Setoid ℝ where
  r x y := ∃ q : ℚ,y=x+(q:ℝ)
  iseqv := ⟨fun x=>⟨0,by simp⟩,by
    rintro x y ⟨q,rfl⟩
    exact ⟨-q,by simp⟩,by
    rintro x y z ⟨q,rfl⟩ ⟨t,rfl⟩
    exact ⟨q+t,by rw [Rat.cast_add,add_assoc]⟩⟩

def ratTranslationLayer (q : ℚ) : Set ℝ :=
  {x | x=(Quotient.mk ratTranslationSetoid x).out+(q:ℝ)}

theorem ratTranslationLayer_cover : (⋃ q : ℚ,ratTranslationLayer q)=univ := by
  apply eq_univ_of_forall
  intro x
  have q := Quotient.exact (Quotient.out_eq (Quotient.mk ratTranslationSetoid x))
  rcases q with ⟨q,hq⟩
  exact mem_iUnion.mpr ⟨q,hq⟩

theorem ratTranslationLayer_no_positive_measurable (q : ℚ)
    {B : Set ℝ} (mB : MeasurableSet B) (hB : B⊆ratTranslationLayer q) :
    uniformReal B=0 := by
  let D := B∩Ioo (0:ℝ) 1
  have mD : MeasurableSet D := mB.inter measurableSet_Ioo
  let r (n : ℕ) : ℚ := ((n:ℚ)+1)⁻¹
  have hpos (n : ℕ) : 0<(r n:ℝ) := by dsimp [r]; positivity
  have hle (n : ℕ) : (r n:ℝ)≤1 := by
    have h : (1:ℚ)≤(n:ℚ)+1 := by
      have hn : 0≤(n:ℚ) := Nat.cast_nonneg n
      linarith
    have hk : r n≤1 := inv_le_one_of_one_le₀ h
    exact_mod_cast hk
  have hr : Injective r := by
    intro n m he
    have h : (n:ℚ)+1=(m:ℚ)+1 := inv_injective he
    exact_mod_cast (add_right_cancel h)
  let F (n : ℕ) : Set ℝ := (fun x : ℝ=>x+(-(r n:ℝ)))⁻¹' D
  have mF (n : ℕ) : MeasurableSet (F n) := (measurable_id.add measurable_const) mD
  have hd : Pairwise (Disjoint on F) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    let a : ℝ := x+(-(r i:ℝ))
    let b : ℝ := x+(-(r j:ℝ))
    have qa : a=(Quotient.mk ratTranslationSetoid a).out+(q:ℝ) := hB hi.1
    have qb : b=(Quotient.mk ratTranslationSetoid b).out+(q:ℝ) := hB hj.1
    have ab : Quotient.mk ratTranslationSetoid a=Quotient.mk ratTranslationSetoid b := by
      apply Quotient.sound
      change ∃ t : ℚ,b=a+(t:ℝ)
      refine ⟨r i-r j,?_⟩
      dsimp [a,b]
      rw [Rat.cast_sub]
      ring
    have hab : a=b := qa.trans (by rw [ab,←qb])
    apply hij
    apply hr
    apply Rat.cast_injective (α:=ℝ)
    dsimp [a,b] at hab
    linarith
  have hbound : (⋃ n,F n)⊆Ioo (0:ℝ) 2 := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    have hnx : x+(-(r n:ℝ)) ∈ Ioo (0:ℝ) 1 := hn.2
    exact ⟨by linarith [hnx.1,hpos n],by linarith [hnx.2,hle n]⟩
  change (volume.restrict (Ioo (0:ℝ) 1)) B=0
  rw [Measure.restrict_apply mB]
  change volume D=0
  by_contra hn
  have hvol : ∀ n,volume (F n)=volume D := fun n=>measure_preimage_add_right volume (-(r n:ℝ)) D
  have he : volume (⋃ n,F n)=∞ := by
    rw [measure_iUnion hd mF]
    simp_rw [hvol]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hn
  have hfin := measure_mono (μ:=volume) hbound
  rw [he,Real.volume_Ioo] at hfin
  exact ENNReal.ofReal_ne_top (top_unique hfin)

theorem ratTranslationLayer_complement_outer_full (q : ℚ) :
    uniformReal (ratTranslationLayer q)ᶜ=1 := by
  let V := toMeasurable uniformReal (ratTranslationLayer q)ᶜ
  have mV : MeasurableSet V := measurableSet_toMeasurable _ _
  have hV : Vᶜ⊆ratTranslationLayer q := by
    have h := compl_subset_compl.mpr (subset_toMeasurable uniformReal (ratTranslationLayer q)ᶜ)
    simpa only [compl_compl] using h
  have hn := ratTranslationLayer_no_positive_measurable q mV.compl hV
  have e := measure_add_measure_compl (μ:=uniformReal) mV
  rw [hn,add_zero,measure_univ] at e
  exact (measure_toMeasurable _).symm.trans e

theorem positive_outer_graph_extract_unused_full_side {A : Set (ℝ×ℝ)}
    (h : 0<(uniformReal.prod uniformReal) A) :
    ∃ q : ℚ, 0<(uniformReal.prod uniformReal) (A∩Prod.fst⁻¹' ratTranslationLayer q) ∧
      uniformReal (ratTranslationLayer q)ᶜ=1 := by
  have he : A=⋃q : ℚ,A∩Prod.fst⁻¹' ratTranslationLayer q := by
    rw [←inter_iUnion,←preimage_iUnion,ratTranslationLayer_cover,preimage_univ,inter_univ]
  by_contra! hn
  have hz (q : ℚ) : (uniformReal.prod uniformReal) (A∩Prod.fst⁻¹' ratTranslationLayer q)=0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt fun hp=>hn q hp (ratTranslationLayer_complement_outer_full q))
  exact not_lt_zero ((measure_iUnion_null hz) ▸ (he ▸ h))

#print axioms positive_outer_graph_extract_unused_full_side
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 1050000
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The exact normalized live subrow carried by the Borel hull of an
arbitrary positive outer relation, not a restriction to a raw set. -/
theorem rawGraphHull_live_subrow (μ : Measure X) [IsFiniteMeasure μ]
    (θ : Measure (X×Y)) [IsFiniteMeasure θ] (hθ : θ.map Prod.fst≤μ)
    (A : Set (X×Y)) (hA : 0<θ A) :
    ∃ (B : Set X) (ρ : Measure (X×Y)), MeasurableSet B ∧ 0<μ B ∧
      ρ.map Prod.fst=μ.restrict B ∧ IsFiniteMeasure ρ ∧
      ∀ C,MeasurableSet C→Disjoint C A→ρ C=0 := by
  let V := toMeasurable θ A
  let σ := θ.restrict V
  have mV : MeasurableSet V := measurableSet_toMeasurable _ _
  have hσ : σ.map Prod.fst≤μ :=
    (Measure.map_mono Measure.restrict_le_self measurable_fst).trans hθ
  let B := partialRowPatch σ Prod.fst μ
  let ρ := normalizedPartialRow σ Prod.fst μ
  have mB : MeasurableSet B := partialRowPatch_measurable _ _ _
  have hr : ρ.map Prod.fst=μ.restrict B := normalizedPartialRow_map measurable_fst hσ
  have hp : 0<μ B := by
    have hσpos : 0<σ univ := by
      change 0<(θ.restrict V) univ
      rw [Measure.restrict_apply_univ,measure_toMeasurable]
      exact hA
    have hM := congrArg (fun ν : Measure X=>ν univ) hr
    change (ρ.map Prod.fst) univ=(μ.restrict B) univ at hM
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] at hM
    exact (hσpos.trans_le ((le_normalizedPartialRow measurable_fst hσ) univ)).trans_eq hM
  refine ⟨B,ρ,mB,hp,hr,normalizedPartialRow_finite measurable_fst hσ,?_⟩
  intro C mC hd
  apply normalizedPartialRow_absolutelyContinuous σ Prod.fst μ
  change θ.restrict V C=0
  rw [Measure.restrict_apply mC]
  exact measured_hull_disjoint_raw_zero θ mC hd

theorem rawGraphHull_fragment (μ : Measure X) [IsFiniteMeasure μ]
    (θ : Measure (X×Y)) [IsFiniteMeasure θ] (hθ : θ.map Prod.fst≤μ)
    (A : Set (X×Y)) (hA : 0<θ A) :
    ∃ ρ : Measure (X×Y), ρ.map Prod.fst≤μ ∧ IsFiniteMeasure ρ ∧ 0<ρ univ ∧
      ∀ C,MeasurableSet C→Disjoint C A→ρ C=0 := by
  let V := toMeasurable θ A
  let ρ := θ.restrict V
  refine ⟨ρ,(Measure.map_mono Measure.restrict_le_self measurable_fst).trans hθ,
    inferInstance,?_,?_⟩
  · change 0<(θ.restrict V) univ
    rw [Measure.restrict_apply_univ,measure_toMeasurable]
    exact hA
  · intro C mC hd
    change θ.restrict V C=0
    rw [Measure.restrict_apply mC]
    exact measured_hull_disjoint_raw_zero θ mC hd

theorem rawGraphLaw_exists_on_positive_outer_partial
    (μ : Measure ℝ) [IsFiniteMeasure μ] (θ : Measure (ℝ×ℝ)) [IsFiniteMeasure θ]
    (hθ : θ.map Prod.fst≤μ) {A : Set (ℝ×ℝ)} (hA : 0<θ A)
    (F : ℝ→ℝ) (hF : A⊆rawGraph F) :
    ∃ B : Set ℝ, MeasurableSet B ∧ 0<μ B ∧
      (rawGraphFamily μ (B.piecewise F (fun _=>0))).Nonempty := by
  obtain ⟨B,ρ,mB,hB,hm,hfin,h0⟩ := rawGraphHull_live_subrow μ θ hθ A hA
  let _ := hfin
  classical
  let f := B.piecewise F (fun _=>0)
  let b := fun x : ℝ=>(x,(0:ℝ))
  let σ := (μ.restrict Bᶜ).map b
  have mb : Measurable b := measurable_id.prodMk measurable_const
  have hmap : (ρ+σ).map Prod.fst=μ := by
    rw [Measure.map_add ρ σ measurable_fst,hm]
    change μ.restrict B+((μ.restrict Bᶜ).map b).map Prod.fst=μ
    rw [Measure.map_map measurable_fst mb]
    change μ.restrict B+(μ.restrict Bᶜ).map id=μ
    rw [Measure.map_id,Measure.restrict_add_restrict_compl mB]
  have H : ρ (Prod.fst⁻¹' Bᶜ)=0 := by
    rw [←Measure.map_apply measurable_fst mB.compl,hm,Measure.restrict_apply mB.compl,
      compl_inter_self,measure_empty]
  refine ⟨B,mB,hB,⟨ρ+σ,?_,hmap⟩⟩
  have hBand : ρ+σ∈rawGraphBand f := by
    apply (rawGraphBand_iff_null_avoidance f _).2
    intro C mC hd
    rw [Measure.add_apply]
    apply add_eq_zero.2
    constructor
    · rw [←measure_inter_add_sdiff C (measurable_fst mB)]
      apply add_eq_zero.2
      refine ⟨h0 _ (mC.inter (measurable_fst mB)) ?_,measure_mono_null (fun _ hz=>hz.2) H⟩
      apply Set.disjoint_left.mpr
      rintro z ⟨hz,hb⟩ ha
      obtain ⟨x,hx⟩ := hF ha
      have h₁ : x=z.1 := congrArg Prod.fst hx
      have hxB : x∈B := h₁.symm ▸ hb
      have he : f x=F x := piecewise_eq_of_mem _ _ _ hxB
      exact (Set.disjoint_left.mp hd hz) ⟨x,by change (x,f x)=z; rwa [he]⟩
    · change ((μ.restrict Bᶜ).map b) C=0
      rw [Measure.map_apply mb mC,Measure.restrict_apply (mb mC)]
      have ez : b⁻¹' C∩Bᶜ=∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr ?_
        rintro x ⟨hx,hxB⟩
        have he : f x=0 := piecewise_eq_of_notMem _ _ _ hxB
        exact (Set.disjoint_left.mp hd hx) ⟨x,Prod.ext rfl he⟩
      rw [ez,measure_empty]
  exact hBand

#print axioms rawGraphHull_live_subrow
#print axioms rawGraphLaw_exists_on_positive_outer_partial
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter Function
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureExtensions
noncomputable section
set_option maxHeartbeats 1750000

theorem rawProductGraphNull_failure_unique_extreme
    (h : ¬rawProductGraphNull uniformReal) :
    ∃ (f : ℝ→ℝ) (ρ₀ ρ₁ : Measure (ℝ×(ℝ))),
      ρ₀∈rawGraphFamily uniformReal f ∧ ρ₁∈rawGraphFamily uniformReal f ∧ ρ₁≠ρ₀ ∧
      AffineExtremeLift (rawGraphFamily uniformReal f) ρ₀ ∧
      ∀ ρ∈rawGraphFamily uniformReal f, AffineExtremeLift (rawGraphFamily uniformReal f) ρ→ρ=ρ₀ := by
  unfold rawProductGraphNull at h
  push Not at h
  obtain ⟨A,hA,hNull,hpos⟩ := h
  obtain ⟨q,hArea,hComplement⟩ := positive_outer_graph_extract_unused_full_side (pos_iff_ne_zero.mpr hpos)
  let B := A∩Prod.fst⁻¹' ratTranslationLayer q
  let μ := uniformReal
  let Θ := μ.prod μ
  have hΘ : Θ.map Prod.fst≤μ := by
    change (μ.prod μ).map Prod.fst≤μ
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  obtain ⟨ν,hν,hfin,hνpos,hνcarrier⟩ := rawGraphHull_fragment μ Θ hΘ B hArea
  let _ := hfin
  let f (x : ℝ) : ℝ := if hy : ∃ y,(x,y)∈B then Real.exp hy.choose else (0:ℝ)
  let b (x : ℝ) : ℝ×(ℝ) := (x,(0:ℝ))
  let j (p : ℝ×ℝ) : ℝ×(ℝ) := (p.1,Real.exp p.2)
  have mb : Measurable b := measurable_id.prodMk measurable_const
  have mj : Measurable j := measurable_fst.prodMk (Real.continuous_exp.measurable.comp measurable_snd)
  let ρ₀ := μ.map b
  let n := ν.map Prod.fst
  let σ := ν.map j
  let τ := (μ-n).map b
  let ρ₁ := σ+τ
  have h0 : ρ₀∈rawGraphFamily μ f := by
    apply (raw_graph_law_actual_membership μ f (fun _=>(0:ℝ)) measurable_const).2
    rw [measure_univ]
    refine le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ) ?_
    rw [←hComplement]
    exact measure_mono (fun x hx=>by
      change (0:ℝ)=f x
      unfold f
      rw [dite_eq_right (show ¬∃ y,(x,y)∈B from fun ⟨y,hy⟩=>hx hy.2)])
  have hBand₁ : ρ₁∈rawGraphBand f := by
    apply (rawGraphBand_iff_null_avoidance f _).2
    intro C mC hC
    rw [Measure.add_apply]
    apply add_eq_zero.2
    constructor
    · change (ν.map j) C=0
      rw [Measure.map_apply mj mC]
      apply hνcarrier _ (mj mC)
      apply Set.disjoint_left.mpr
      intro p hp hz
      have existsY : ∃ y,(p.1,y)∈B := ⟨p.2,hz⟩
      have he : existsY.choose=p.2 := hA p.1 existsY.choose_spec.1 hz.1
      apply (Set.disjoint_left.mp hC hp)
      refine ⟨p.1,?_⟩
      change (p.1,f p.1)=j p
      unfold f
      rw [dite_eq_left existsY,he]
    · have ht : τ≤ρ₀ := Measure.map_mono (Measure.sub_le) mb
      have hz : ρ₀ C=0 := (rawGraphBand_iff_null_avoidance f ρ₀).mp h0.1 C mC hC
      exact nonpos_iff_eq_zero.mp ((ht C).trans_eq hz)
  have hm₁ : ρ₁.map Prod.fst=μ := by
    change (σ+τ).map Prod.fst=μ
    rw [Measure.map_add σ τ measurable_fst]
    change (ν.map j).map Prod.fst+((μ-n).map b).map Prod.fst=μ
    rw [Measure.map_map measurable_fst mj,Measure.map_map measurable_fst mb]
    change n+(μ-n).map id=μ
    rw [Measure.map_id,add_comm,Measure.sub_add_cancel_of_le hν]
  have h1 : ρ₁∈rawGraphFamily μ f := ⟨hBand₁,hm₁⟩
  let J : Set (ℝ×(ℝ)) := {p | p.2 ≠ (0:ℝ)}
  have mJ : MeasurableSet J := (measurable_snd (MeasurableSet.singleton ((0:ℝ)))).compl
  have hzero : ρ₀ J=0 := by
    change (μ.map b) J=0
    rw [Measure.map_apply mb mJ]
    have e : b⁻¹' J=∅ := by ext x; simp [b,J]
    rw [e,measure_empty]
  have h1J : 0<ρ₁ J := by
    change 0<(σ+τ) J
    rw [Measure.add_apply]
    have hσ : 0<σ J := by
      change 0<(ν.map j) J
      rw [Measure.map_apply mj mJ]
      have e : j⁻¹' J=univ := by ext x; simp [j,J,Real.exp_ne_zero]
      rwa [e]
    exact hσ.trans_le le_self_add
  refine ⟨f,ρ₀,ρ₁,h0,h1,by intro h; rw [h,hzero] at h1J; exact not_lt_zero h1J,?_,?_⟩
  · apply (rawGraphFamily_extreme_is_borel_selector μ f ρ₀ h0).2
    exact ⟨fun _=>(0:ℝ),measurable_const,rfl,
      (raw_graph_law_actual_membership μ f (fun _=>(0:ℝ)) measurable_const).1 h0⟩
  · intro ρ hρ hExtreme
    obtain ⟨g,mg,hg,hfull⟩ := (rawGraphFamily_extreme_is_borel_selector μ f ρ hρ).1 hExtreme
    let k : ℝ→ℝ := Real.log ∘ g
    have mk : Measurable k := Real.measurable_log.comp mg
    let D : Set ℝ := {x | g x≠(0:ℝ)}
    let T : Set ℝ := {x | g x=f x}
    have mD : MeasurableSet D := (mg (MeasurableSet.singleton ((0:ℝ)))).compl
    have hTN : μ (D∩T)=0 := by
      apply measure_mono_null ?_ (hNull k mk)
      intro x hx
      have he : g x=f x := hx.2
      have existY : ∃ y,(x,y)∈B := by
        by_contra hn
        have e : f x=(0:ℝ) := dite_eq_right hn
        exact hx.1 (he.trans e)
      change (x,k x)∈A
      have hk : k x=existY.choose := by
        change Real.log (g x)=existY.choose
        rw [he,show f x=Real.exp existY.choose from dite_eq_left existY]
        exact Real.log_exp _
      rw [hk]
      exact existY.choose_spec.1
    have hD : μ D=0 := by
      let W := toMeasurable μ T
      have mW : MeasurableSet W := measurableSet_toMeasurable _ _
      have e : μ W=μ univ := (measure_toMeasurable _).trans hfull
      have hz : μ Wᶜ=0 := by rw [measure_compl mW (measure_ne_top _ _),e,tsub_self]
      rw [←measure_inter_add_sdiff D mW]
      have hDC : μ (D\W)=0 := measure_mono_null (fun _ h'=>h'.2) hz
      have hDW : μ (D∩W)=0 := by
        rw [inter_comm,measured_hull_inter_raw μ mD,inter_comm,hTN]
      rw [hDC,hDW,zero_add]
    have hAE : ∀ᵐ x∂μ,g x=(0:ℝ) := by simpa only [ae_iff,D,mem_ofPred_eq] using hD
    rw [hg]
    exact Measure.map_congr (hAE.mono fun _ hz=>Prod.ext rfl hz)

#print axioms rawProductGraphNull_failure_unique_extreme
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter Function
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.OrbitalComposition.LusinRead
open scoped ENNReal Classical
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureExtensions
noncomputable section
set_option maxHeartbeats 1250000

def positiveBorelAgreementOnUnit : Prop :=
  ∀ f : ℝ→ℝ, ∃ g : ℝ→ℝ, Measurable g ∧ 0<uniformReal {x | g x=f x}

def positiveContinuousAgreementOnUnit : Prop :=
  ∀ f : ℝ→ℝ, ∃ g : ℝ→ℝ, Continuous g ∧ 0<uniformReal {x | g x=f x}

theorem positiveBorelAgreementOnUnit_iff_continuous :
    positiveBorelAgreementOnUnit↔positiveContinuousAgreementOnUnit := by
  constructor
  · intro h f
    obtain ⟨g,mg,hg⟩ := h f
    let D : Set ℝ := {x | g x=f x}
    have hD : 0<uniformReal D := hg
    obtain ⟨K,hK,hc,hsmall⟩ := exists_compact_continuousOn_measure_compl_lt uniformReal g mg hD.ne'
    let u : C(K,ℝ) := ⟨fun x=>g x,hc.domRestrict⟩
    obtain ⟨v,hv⟩ := u.exists_restrict_eq hK.isClosed
    have hpos : 0<uniformReal (D∩K) := by
      by_contra! hn
      have h : uniformReal D = uniformReal (D\K) := by
        rw [←measure_inter_add_sdiff D hK.isClosed.measurableSet,nonpos_iff_eq_zero.mp hn,zero_add]
      have hle : uniformReal (D\K)≤uniformReal Kᶜ := measure_mono (fun _ hx=>hx.2)
      exact not_lt_of_ge (h.trans_le hle) hsmall
    refine ⟨v,v.continuous,hpos.trans_le (measure_mono ?_)⟩
    intro x hx
    have e := congrArg (fun ψ : C(K,ℝ)=>ψ ⟨x,hx.2⟩) hv
    change v x=g x at e
    exact e.trans hx.1
  · intro h f
    obtain ⟨g,hg,h⟩ := h f
    exact ⟨g,hg.measurable,h⟩

theorem positiveBorelAgreementOnUnit_transport
    (h : positiveBorelAgreementOnUnit) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (f : ℝ→ℝ) :
    ∃ g : ℝ→ℝ,Measurable g ∧ 0<μ {x | g x=f x} := by
  obtain ⟨U,Q,hU,hQ,_,hInv⟩ := exists_unconditional_uniform_iso μ
  obtain ⟨g,mg,hg⟩ := h (f ∘ Q)
  let D : Set ℝ := {u | g u=f (Q u)}
  let H : Set ℝ := {u | U (Q u)=u}
  have mH : MeasurableSet H := measurableSet_eq_fun (hU.measurable.comp hQ.measurable) measurable_id
  have hz : uniformReal Hᶜ=0 := ae_iff.mp hInv
  have hp : 0<uniformReal (D∩H) := by
    have h : uniformReal (D\H)=0 := measure_mono_null (fun _ hx=>hx.2) hz
    have hc := measure_inter_add_sdiff (μ:=uniformReal) D mH
    rw [h,add_zero] at hc
    exact hc.symm ▸ hg
  let k := g ∘ U
  have mk : Measurable k := mg.comp hU.measurable
  let T : Set ℝ := {x | k x=f x}
  refine ⟨k,mk,hp.trans_le ?_⟩
  have hsub : D∩H⊆Q⁻¹' T := by
    rintro u ⟨hu,hhu⟩
    change g (U (Q u))=f (Q u)
    rw [show U (Q u)=u from hhu]
    exact hu
  exact (measure_mono hsub).trans ((Measure.le_map_apply hQ.measurable.aemeasurable T).trans_eq
    (congrArg (fun ν : Measure ℝ=>ν T) hQ.map_eq))

theorem positiveBorelAgreementOnUnit_every_patch
    (h : positiveBorelAgreementOnUnit) (f : ℝ→ℝ) {B : Set ℝ} (mB : MeasurableSet B)
    (hB : 0<uniformReal B) :
    ∃ g : ℝ→ℝ,Measurable g ∧ 0<uniformReal (B∩{x | g x=f x}) := by
  let μ := uniformReal
  let ν := (μ B)⁻¹ • μ.restrict B
  let _ : IsProbabilityMeasure ν := ⟨by
    change ((μ B)⁻¹ • μ.restrict B) univ=1
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hB.ne' (measure_ne_top _ _)]⟩
  have hν : ν≪μ := Measure.restrict_le_self.absolutelyContinuous.smul_left _
  let _ : NullSingletonClass ν := ⟨fun x=>hν (by
    change (volume.restrict (Ioo (0:ℝ) 1)) {x}=0
    exact Measure.restrict_le_self.absolutelyContinuous (measure_singleton (μ:=volume) x))⟩
  obtain ⟨g,mg,hg⟩ := positiveBorelAgreementOnUnit_transport h ν f
  refine ⟨g,mg,?_⟩
  change 0<((μ B)⁻¹ • μ.restrict B) {x | g x=f x} at hg
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' mB,inter_comm] at hg
  by_contra! hn
  rw [nonpos_iff_eq_zero.mp hn,mul_zero] at hg
  exact not_lt_zero hg

theorem positiveBorelAgreementOnUnit_full_selector {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] (h : positiveBorelAgreementOnUnit) (f : ℝ→Y) :
    ∃ g : ℝ→Y, Measurable g ∧ uniformReal {x | g x=f x}=1 := by
  let e := embeddingReal Y
  have me : MeasurableEmbedding e := measurableEmbedding_embeddingReal Y
  obtain ⟨g,V,mg,mV,he,hn⟩ := raw_graph_trace_essential_union_attained uniformReal (rawGraph (e ∘ f))
  have hV : uniformReal Vᶜ=0 := by
    by_contra hnV
    obtain ⟨k,mk,hk⟩ := positiveBorelAgreementOnUnit_every_patch h (e ∘ f) mV.compl (pos_iff_ne_zero.mpr hnV)
    have hsub : Vᶜ∩{x | k x=(e ∘ f) x}⊆rawGraphTrace (rawGraph (e ∘ f)) k\V :=
      fun x hx=>⟨⟨x,Prod.ext rfl hx.2.symm⟩,hx.1⟩
    exact not_lt_zero (measure_mono_null hsub (hn k mk) ▸ hk)
  have hVal : uniformReal V=1 := by
    have h := measure_add_measure_compl (μ:=uniformReal) mV
    rwa [hV,add_zero,measure_univ] at h
  have hTrace := he univ MeasurableSet.univ
  rw [univ_inter,univ_inter,hVal] at hTrace
  let k := me.invFun ∘ g
  refine ⟨k,me.measurable_invFun.comp mg,le_antisymm (measure_mono (subset_univ _) |>.trans_eq measure_univ) ?_⟩
  rw [←hTrace]
  apply measure_mono
  intro x hx
  obtain ⟨y,hy⟩ := hx
  have hY : y=x := congrArg Prod.fst hy
  subst y
  change me.invFun (g x)=f x
  rw [←show e (f x)=g x from congrArg Prod.snd hy,me.leftInverse_invFun]

theorem positiveBorelAgreementOnUnit_iff_extreme_graphs :
    positiveBorelAgreementOnUnit ↔
      ∀ f : ℝ→ℝ,∃ ρ∈rawGraphFamily uniformReal f,AffineExtremeLift (rawGraphFamily uniformReal f) ρ := by
  constructor
  · intro h f
    obtain ⟨g,mg,hg⟩ := positiveBorelAgreementOnUnit_full_selector h f
    let ρ := uniformReal.map fun x=>(x,g x)
    have hm : ρ∈rawGraphFamily uniformReal f :=
      (raw_graph_law_actual_membership uniformReal f g mg).2 (hg.trans measure_univ.symm)
    exact ⟨ρ,hm,(rawGraphFamily_extreme_is_borel_selector uniformReal f ρ hm).2
      ⟨g,mg,rfl,hg.trans measure_univ.symm⟩⟩
  · intro h f
    obtain ⟨ρ,mρ,hρ⟩ := h f
    obtain ⟨g,mg,_,he⟩ := (rawGraphFamily_extreme_is_borel_selector uniformReal f ρ mρ).1 hρ
    refine ⟨g,mg,?_⟩
    rw [he,measure_univ]
    exact zero_lt_one

#print axioms positiveBorelAgreementOnUnit_iff_extreme_graphs
#print axioms positiveBorelAgreementOnUnit_iff_continuous
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter Function
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureExtensions
noncomputable section
set_option maxHeartbeats 1350000

theorem rawOuterFull_on_event {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {T : Set X} (hT : μ T=μ univ) {B : Set X} (mB : MeasurableSet B) :
    μ (B∩T)=μ B := by
  let V := toMeasurable μ T
  have mV : MeasurableSet V := measurableSet_toMeasurable _ _
  have hV : μ V=μ univ := (measure_toMeasurable _).trans hT
  have hZ : μ Vᶜ=0 := by rw [measure_compl mV (measure_ne_top _ _),hV,tsub_self]
  have he : μ (B∩V)=μ B := by
    have hb : μ (B\V)=0 := measure_mono_null (fun _ hz=>hz.2) hZ
    rw [←measure_inter_add_sdiff B mV,hb,add_zero]
  rw [←he,inter_comm B T,inter_comm B V,measured_hull_inter_raw μ mB]

def rawGraphHasNoExtremeExtension (μ : Measure ℝ) : Prop :=
  ∃ f : ℝ→ℝ,(rawGraphFamily μ f).Nonempty ∧
    ∀ ρ∈rawGraphFamily μ f, ¬AffineExtremeLift (rawGraphFamily μ f) ρ

theorem rawGraph_square_iff_both_fail :
    rawGraphHasNoExtremeExtension uniformReal ↔
    ¬positiveBorelAgreementOnUnit ∧ ¬rawGraphAllJointNull uniformReal ℝ := by
  constructor
  · rintro ⟨f,hFeasible,hNo⟩
    constructor
    · intro h
      obtain ⟨ρ,mρ,hρ⟩ := positiveBorelAgreementOnUnit_iff_extreme_graphs.1 h f
      exact hNo ρ mρ hρ
    · intro h
      obtain ⟨g,_,_,_,hm,he,_,_⟩ := rawGraphFamily_GN_maximizing_extreme uniformReal f h hFeasible univ MeasurableSet.univ
      exact hNo _ hm he
  · rintro ⟨hW,hG⟩
    have hP : ¬rawProductGraphNull uniformReal := fun h=>hG (rawProductGraphNull_all_joint h)
    unfold rawProductGraphNull at hP
    push Not at hP
    obtain ⟨A,hA,hAT,hAP⟩ := hP
    unfold positiveBorelAgreementOnUnit at hW
    push Not at hW
    obtain ⟨F₀,h₀⟩ := hW
    let F (x : ℝ) := if h : ∃ y,(x,y)∈A then h.choose else F₀ x
    have hF : A⊆rawGraph F := by
      intro p hp
      let h : ∃ y,(p.1,y)∈A := ⟨p.2,hp⟩
      refine ⟨p.1,Prod.ext rfl ?_⟩
      change F p.1=p.2
      simp only [F,dite_eq_left h]
      exact hA p.1 h.choose_spec hp
    have hT (g : ℝ→ℝ) (mg : Measurable g) : uniformReal {x | g x=F x}=0 := by
      apply measure_mono_null (t:=rawGraphTrace A g ∪ {x | g x=F₀ x}) ?_
        (measure_union_null (hAT g mg) (nonpos_iff_eq_zero.mp (h₀ g mg)))
      intro x hx
      by_cases h : ∃ y,(x,y)∈A
      · exact Or.inl (by
          change (x,g x)∈A
          rw [show g x=F x from hx,show F x=h.choose from dite_eq_left h]
          exact h.choose_spec)
      · exact Or.inr (hx.trans (dite_eq_right h))
    have hMarg : (uniformReal.prod uniformReal).map Prod.fst≤uniformReal := by
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    obtain ⟨B,mB,hB,hFeasible⟩ :=
      rawGraphLaw_exists_on_positive_outer_partial uniformReal _ hMarg (pos_iff_ne_zero.mpr hAP) F hF
    let f := B.piecewise F (fun _=>0)
    refine ⟨f,hFeasible,?_⟩
    intro ρ hρ he
    obtain ⟨g,mg,_,hg⟩ := (rawGraphFamily_extreme_is_borel_selector uniformReal f ρ hρ).1 he
    have hz : uniformReal (B∩{x | g x=f x})=0 :=
      measure_mono_null (fun x hx=>hx.2.trans (piecewise_eq_of_mem _ _ _ hx.1)) (hT g mg)
    have hEq := rawOuterFull_on_event uniformReal hg mB
    rw [hz] at hEq
    rw [←hEq] at hB
    exact not_lt_zero hB

#print axioms rawGraph_square_iff_both_fail
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter Function
open InvariantsUniversality.Transport.ConditionalRead
open InvariantsUniversality.Transport.InvertibleSampler
open scoped ENNReal Classical
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureExtensions
noncomputable section
set_option maxHeartbeats 1450000
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem measurable_union_partition_pasting (P : MeasureCellPartition (univ : Set X) ℕ)
    (g : ℕ→X→Y) (m : ∀ n,Measurable (g n)) :
    ∃ k : X→Y,Measurable k ∧ ∀ n x,x∈P.cells n→k x=g n x := by
  have ha (x : X) : ∃ n,x∈P.cells n := by
    apply mem_iUnion.mp
    rw [P.cover]
    exact mem_univ x
  let k (x : X) := g (ha x).choose x
  have hk n x (hx : x∈P.cells n) : k x=g n x := by
    have e : (ha x).choose=n := by
      by_contra hn
      exact (Set.disjoint_left.mp (P.disjoint hn)) (ha x).choose_spec hx
    change g (ha x).choose x=_
    rw [e]
  refine ⟨k,?_,hk⟩
  intro B mB
  have e : k⁻¹' B=⋃ n,P.cells n∩g n⁻¹' B := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := ha x
      exact mem_iUnion.mpr ⟨n,hn,by simpa only [mem_preimage,←hk n x hn] using hx⟩
    · intro hx
      obtain ⟨n,hn,hB⟩ := mem_iUnion.mp hx
      simpa only [mem_preimage,hk n x hn] using hB
  rw [e]
  exact MeasurableSet.iUnion fun n=>(P.measurable n).inter (m n mB)

theorem rawGraphFamily_GN_exact_countable_purification
    [StandardBorelSpace Y] [Nonempty Y] (μ : Measure X) [IsFiniteMeasure μ]
    (hAtom : EventAtomlessOn μ (univ : Set X)) (f : X→Y) (hGN : rawGraphAllJointNull μ Y)
    (θ : Measure (X×Y)) (hθ : θ∈rawGraphFamily μ f)
    (C : MeasureCellPartition (univ : Set (X×Y)) ℕ) :
    ∃ ρ∈rawGraphFamily μ f, AffineExtremeLift (rawGraphFamily μ f) ρ ∧
      ∀ n,ρ (C.cells n)=θ (C.cells n) := by
  have hm : θ.map Prod.fst=μ := hθ.2
  have hU := congrArg (fun ν : Measure X=>ν univ) hm
  change (θ.map Prod.fst) univ=μ univ at hU
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at hU
  let _ : IsFiniteMeasure θ := ⟨hU ▸ measure_lt_top μ univ⟩
  choose g V mg mV hF _ hVal hUpper using fun n=>
    rawGraphFamily_GN_maximizing_extreme μ f hGN ⟨θ,hθ⟩ (C.cells n) (C.measurable n)
  let b (n : ℕ) := (θ.restrict (C.cells n)).map Prod.fst
  have hsum : Measure.sum b=μ := by
    change Measure.sum (fun n=>(θ.restrict (C.cells n)).map Prod.fst)=μ
    rw [←Measure.map_sum measurable_fst.aemeasurable,
      ←Measure.restrict_iUnion C.disjoint C.measurable,C.cover,Measure.restrict_univ,hm]
  have hBm (n : ℕ) : (b n) (V n)ᶜ=0 := by
    have h := hUpper n θ hθ (V n)ᶜ (mV n).compl
    rw [compl_inter_self,measure_empty] at h
    change ((θ.restrict (C.cells n)).map Prod.fst) (V n)ᶜ=0
    rw [Measure.map_apply measurable_fst (mV n).compl,Measure.restrict_apply (measurable_fst (mV n).compl),inter_comm]
    exact nonpos_iff_eq_zero.mp h
  let H (n : ℕ) := (fun x=>(x,g n x))⁻¹' C.cells n
  have mH (n : ℕ) : MeasurableSet (H n) := (measurable_id.prodMk (mg n)) (C.measurable n)
  have hVH (n : ℕ) : μ (V n\H n)=0 := by
    have h := hVal n (H n)ᶜ (mH n).compl
    rw [rawGraph_map_outerMass μ (mg n)] at h
    have e : rawGraphTrace (C.cells n ∩ Prod.fst⁻¹' (H n)ᶜ) (g n)=∅ := by
      ext x
      change ((x,g n x)∈C.cells n ∧ x∉H n)↔x∈(∅ : Set X)
      exact ⟨fun hx=>hx.2 hx.1,fun h'=>h'.elim⟩
    rw [e,measure_empty,inter_comm] at h
    exact h.symm
  let G (i : ℕ) (j : Fin ((fun _ : ℕ=>0) i)) : X→ℝ≥0∞ := Fin.elim0 j
  obtain ⟨P,⟨hmom,_⟩,hsupp⟩ :=
    countable_supported_moment_assignment μ hAtom G (fun _ j=>Fin.elim0 j)
      (fun _ j=>Fin.elim0 j) V mV b hsum hBm
  have hc (i : ℕ) : μ (P.cells i)=θ (C.cells i) := by
    have hle : b i≤μ := Measure.le_sum (μ:=b) i |>.trans_eq hsum
    let _ : IsFiniteMeasure (b i) := isFiniteMeasure_of_le _ hle
    have e := congrArg ENNReal.ofReal (hmom i)
    simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),
      Measure.restrict_apply_univ,b,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] using e
  have hPH (i : ℕ) : μ (P.cells i\H i)=0 := by
    refine measure_mono_null (t:=(P.cells i\V i)∪(V i\H i)) ?_
      (measure_union_null (hsupp i) (hVH i))
    intro x hx
    by_cases hv : x∈V i
    · exact Or.inr ⟨hv,hx.2⟩
    · exact Or.inl ⟨hx.1,hv⟩
  obtain ⟨k,mk,hk⟩ := measurable_union_partition_pasting P g mg
  let T := {x | k x=f x}
  let W := toMeasurable μ T
  have mW : MeasurableSet W := measurableSet_toMeasurable _ _
  have h0 : μ Wᶜ=0 := by
    have hz (i : ℕ) : μ (P.cells i∩Wᶜ)=0 := by
      let B := P.cells i∩Wᶜ
      have mB : MeasurableSet B := (P.measurable i).inter mW.compl
      have e : B∩{x | g i x=f x}=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hx.1.2 (subset_toMeasurable _ _ ((hk i x hx.1.1).trans hx.2))
      have hw := (raw_graph_law_actual_membership μ f _ (mg i)).1 (hF i)
      have h := rawOuterFull_on_event μ hw mB
      rw [e,measure_empty] at h
      exact h.symm
    have eq : Wᶜ=⋃ i,P.cells i∩Wᶜ := by
      rw [←iUnion_inter,P.cover,univ_inter]
    rw [eq]
    exact measure_iUnion_null hz
  have hT : μ T=μ univ := by
    have hh := measure_add_measure_compl (μ:=μ) mW
    rw [h0,add_zero] at hh
    exact (measure_toMeasurable _).symm.trans hh
  let ρ := μ.map fun x=>(x,k x)
  have hρ : ρ∈rawGraphFamily μ f := (raw_graph_law_actual_membership μ f _ mk).2 hT
  refine ⟨ρ,hρ,(rawGraphFamily_extreme_is_borel_selector μ f ρ hρ).2 ⟨k,mk,rfl,hT⟩,?_⟩
  intro n
  have hGood : ∀ᵐ x∂μ,∀ i,x∈P.cells i→x∈H i :=
    ae_all_iff.2 (fun i=>ae_iff.mpr (by
      have e : {x | ¬(x∈P.cells i→x∈H i)}=P.cells i\H i := by ext x; simp
      rw [e,hPH]))
  have e : (fun x=>(x,k x))⁻¹' C.cells n =ᵐ[μ] P.cells n := by
    filter_upwards [hGood] with x hx
    apply propext
    constructor
    · intro h
      have Xcov : x∈⋃ i,P.cells i := by rw [P.cover]; exact mem_univ x
      obtain ⟨i,hi⟩ := mem_iUnion.mp Xcov
      have hiH := hx i hi
      have hiC : (x,k x)∈C.cells i := by
        change (x,g i x)∈C.cells i at hiH
        rwa [hk i x hi]
      by_cases hn : i=n
      · exact hn ▸ hi
      · exact False.elim ((Set.disjoint_left.mp (C.disjoint hn)) hiC h)
    · intro h
      have h' := hx n h
      change (x,g n x)∈C.cells n at h'
      change (x,k x)∈C.cells n
      rwa [hk n x h]
  have m : Measurable (fun x : X=>(x,k x)) := measurable_id.prodMk mk
  change (μ.map fun x=>(x,k x)) (C.cells n)=θ (C.cells n)
  rw [Measure.map_apply m (C.measurable n),measure_congr e,hc n]

theorem uniformReal_eventAtomless : EventAtomlessOn uniformReal (univ : Set ℝ) := by
  let _ : NullSingletonClass uniformReal := ⟨fun x=>by
    change (volume.restrict (Ioo (0:ℝ) 1)) {x}=0
    exact Measure.restrict_le_self.absolutelyContinuous (measure_singleton (μ:=volume) x)⟩
  intro A _ mA hA
  let w := uniformReal A / 2
  have hFin := measure_ne_top uniformReal A
  have hW : 0<w := ENNReal.div_pos hA.ne' ENNReal.ofNat_ne_top
  have hLT : w<uniformReal A := ENNReal.half_lt_self hA.ne' hFin
  obtain ⟨B,mB,hB,eB⟩ := atomless_borel_subset_exact_measure uniformReal mA w hLT.le
  refine ⟨B,hB,mB,eB ▸ hW,?_⟩
  rw [measure_sdiff hB mB.nullMeasurableSet (measure_ne_top _ _),eB]
  exact tsub_pos_of_lt hLT

#print axioms rawGraphFamily_GN_exact_countable_purification
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter Function
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical Topology
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureExtensions
noncomputable section
set_option maxHeartbeats 1350000
variable {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace A]

abbrev GraphOriginalEvent (A : Type*) [MeasurableSpace A] := {C : Set A // MeasurableSet C}

def rawGraphOriginalSetwiseRead (ρ : Measure A) (C : GraphOriginalEvent A) : ℝ := ρ.real C.val

theorem finite_events_read_from_countable_partition
    (F : Finset (GraphOriginalEvent A)) :
    ∃ C : MeasureCellPartition (univ : Set A) ℕ,
      ∀ p q : Measure A, (∀ n,p (C.cells n)=q (C.cells n)) →
        ∀ B∈F,p B.val=q B.val := by
  let T := ↥F
  let v (x : A) (B : T) : Bool := decide (x∈B.val.val)
  have mv : Measurable v := by
    rw [measurable_pi_iff]
    intro B
    apply measurable_to_bool
    have e : (fun x=>v x B)⁻¹' {true}=B.val.val := by ext x; simp [v]
    rw [e]
    exact B.val.prop
  let G := T→Bool
  let k : G ↪ ℕ := ⟨fun s=>(Fintype.equivFin G s).val,
    fun _ _ h=>(Fintype.equivFin G).injective (Fin.ext h)⟩
  have mk : Measurable k := measurable_of_countable k
  let u (x : A) := k (v x)
  have mu : Measurable u := mk.comp mv
  let D (n : ℕ) : Set A := u⁻¹' {n}
  have mD (n : ℕ) : MeasurableSet (D n) := mu (MeasurableSet.singleton _)
  have hd : Pairwise (Disjoint on D) := by
    intro i j h
    exact Set.disjoint_left.mpr (fun x (hx : u x=i) (hy : u x=j)=>h (hx.symm.trans hy))
  have hu : (⋃ n,D n)=univ := Set.eq_univ_of_forall fun x=>mem_iUnion.mpr ⟨u x,rfl⟩
  refine ⟨⟨D,mD,hd,hu⟩,?_⟩
  intro p q h B hB
  change (∀ n,p (D n)=q (D n)) at h
  let J := {n : ℕ | ∃ x∈B.val,u x=n}
  have e : B.val=⋃ n : J,D n.val := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨u x,x,hx,rfl⟩,rfl⟩
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      obtain ⟨y,hy,hu'⟩ := n.prop
      have hv : v x=v y := k.injective ((show u x=n.val from hn).trans hu'.symm)
      have ht := congrFun hv ⟨B,hB⟩
      change decide (x∈B.val)=decide (y∈B.val) at ht
      simpa only [decide_eq_true hy,decide_eq_true_eq] using ht
  have hd' : Pairwise (Disjoint on fun n : J=>D n.val) :=
    fun _ _ hn=>hd (fun e=>hn (Subtype.ext e))
  rw [e,measure_iUnion hd' (fun n=>mD n.val),measure_iUnion hd' (fun n=>mD n.val)]
  exact tsum_congr fun n=>h n.val

def RawGraphSetwiseDense (μ : Measure X) (f : X→Y) : Prop :=
  ∀ θ∈rawGraphFamily μ f, rawGraphOriginalSetwiseRead θ∈
    closure (rawGraphOriginalSetwiseRead ''
      {ρ | ρ∈rawGraphFamily μ f ∧ AffineExtremeLift (rawGraphFamily μ f) ρ})

theorem rawGraph_countable_purification_implies_setwise_density
    (μ : Measure X) (f : X→Y)
    (h : ∀ θ∈rawGraphFamily μ f,∀ C : MeasureCellPartition (univ : Set (X×Y)) ℕ,
      ∃ ρ∈rawGraphFamily μ f,AffineExtremeLift (rawGraphFamily μ f) ρ ∧
        ∀ n,ρ (C.cells n)=θ (C.cells n)) :
    RawGraphSetwiseDense μ f := by
  intro θ hθ
  let Z := GraphOriginalEvent (X×Y)
  have hx (F : Finset Z) : ∃ ρ∈rawGraphFamily μ f,
      AffineExtremeLift (rawGraphFamily μ f) ρ ∧
      ∀ B∈F,rawGraphOriginalSetwiseRead ρ B=rawGraphOriginalSetwiseRead θ B := by
    obtain ⟨C,hC⟩ := finite_events_read_from_countable_partition F
    obtain ⟨ρ,hρ,hE,hEq⟩ := h θ hθ C
    exact ⟨ρ,hρ,hE,fun B hB=>congrArg ENNReal.toReal (hC ρ θ hEq B hB)⟩
  choose ρ hρ hE hVal using hx
  have hT : Tendsto (fun F : Finset Z=>rawGraphOriginalSetwiseRead (ρ F))
      atTop (𝓝 (rawGraphOriginalSetwiseRead θ)) := by
    apply tendsto_pi_nhds.2
    intro B
    have hev : (fun F : Finset Z=>rawGraphOriginalSetwiseRead (ρ F) B)=ᶠ[atTop]
        (fun _=>rawGraphOriginalSetwiseRead θ B) := by
      filter_upwards [eventually_ge_atTop ({B} : Finset Z)] with F hF
      exact hVal F B (hF (Finset.mem_singleton_self B))
    exact tendsto_const_nhds.congr' hev.symm
  exact mem_closure_of_tendsto hT (.of_forall fun F=>⟨ρ F,⟨hρ F,hE F⟩,rfl⟩)

theorem rawGraph_setwise_density_implies_unique_extreme_singleton
    (μ : Measure X) [IsFiniteMeasure μ] (f : X→Y) (h : RawGraphSetwiseDense μ f)
    (ρ : Measure (X×Y)) (hρ : ρ∈rawGraphFamily μ f)
    (_ : AffineExtremeLift (rawGraphFamily μ f) ρ)
    (hu : ∀ η∈rawGraphFamily μ f,AffineExtremeLift (rawGraphFamily μ f) η → η=ρ) :
    ∀ θ∈rawGraphFamily μ f,θ=ρ := by
  intro θ hθ
  have hsub : rawGraphOriginalSetwiseRead ''
      {σ | σ∈rawGraphFamily μ f ∧ AffineExtremeLift (rawGraphFamily μ f) σ} ⊆
      {rawGraphOriginalSetwiseRead ρ} := by
    rintro p ⟨σ,⟨hσ,eσ⟩,rfl⟩
    rw [hu σ hσ eσ]
    exact mem_singleton _
  have he : rawGraphOriginalSetwiseRead θ=rawGraphOriginalSetwiseRead ρ := by
    apply Set.mem_singleton_iff.mp
    have hh := closure_mono hsub (h θ hθ)
    rwa [isClosed_singleton.closure_eq] at hh
  have fin {σ : Measure (X×Y)} (hσ : σ∈rawGraphFamily μ f) : IsFiniteMeasure σ := by
    have hmap := congrArg (fun ν : Measure X=>ν univ) hσ.2
    change (σ.map Prod.fst) univ=μ univ at hmap
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at hmap
    exact ⟨hmap ▸ measure_lt_top μ univ⟩
  let _ := fin hθ
  let _ := fin hρ
  apply Measure.ext
  intro B mB
  have e := congrFun he ⟨B,mB⟩
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 e

#print axioms rawGraph_countable_purification_implies_setwise_density
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory ProbabilityTheory Set Filter Function MeasurableSpace
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureExtensions
noncomputable section
set_option maxHeartbeats 1450000

def positiveContinuousAgreementOnReal : Prop :=
  ∀ f : ℝ→ℝ,∃ g : ℝ→ℝ,Continuous g ∧ 0<volume {x | g x=f x}

theorem positiveContinuousAgreementOnUnit_iff_real :
    positiveContinuousAgreementOnUnit ↔ positiveContinuousAgreementOnReal := by
  constructor
  · intro h f
    obtain ⟨g,hg,h⟩ := h f
    exact ⟨g,hg,h.trans_le (Measure.restrict_le_self _)⟩
  · intro h f
    let F (x : ℝ) := f (x-(Int.floor x:ℝ))
    obtain ⟨g,cg,hg⟩ := h F
    let G (n : ℤ) (x : ℝ) := g (x+(n:ℝ))
    by_contra! hN
    have hz (n : ℤ) : uniformReal {x | G n x=f x}=0 :=
      nonpos_iff_eq_zero.mp (hN (G n) (cg.comp (continuous_id.add continuous_const)))
    let E := {x | g x=F x}
    let D (n : ℤ) := Ioo ((n:ℝ)) ((n:ℝ)+1)
    have hz' (n : ℤ) : volume (E∩D n)=0 := by
      let Z := {x | G n x=f x}∩Ioo (0:ℝ) 1
      have hVol : volume Z=0 := by
        have h := hz n
        unfold uniformReal at h
        rwa [Measure.restrict_apply' measurableSet_Ioo] at h
      have hs : E∩D n⊆(fun x : ℝ=>x+(-(n:ℝ)))⁻¹' Z := by
        intro x hx
        have hD : (n:ℝ)<x ∧ x<(n:ℝ)+1 := hx.2
        have hFloor : Int.floor x=n := Int.floor_eq_iff.2 ⟨hD.1.le,hD.2⟩
        have he : g x=f (x-(Int.floor x:ℝ)) := hx.1
        refine ⟨?_,?_,?_⟩
        · change g (x+(-(n:ℝ))+(n:ℝ))=f (x+(-(n:ℝ)))
          rw [add_assoc,neg_add_cancel,add_zero,←sub_eq_add_neg,←hFloor]
          exact he
        · linarith [hD.1]
        · linarith [hD.2]
      exact measure_mono_null hs ((measure_preimage_add_right volume (-(n:ℝ)) Z).trans hVol)
    have hCover : E⊆range (fun n : ℤ=>(n:ℝ)) ∪ ⋃n : ℤ,E∩D n := by
      intro x hx
      by_cases he : (Int.floor x:ℝ)=x
      · exact Or.inl ⟨Int.floor x,he⟩
      · exact Or.inr (mem_iUnion.mpr ⟨Int.floor x,hx,
          lt_of_le_of_ne (Int.floor_le x) he,Int.lt_floor_add_one x⟩)
    have hZ : volume E=0 := measure_mono_null hCover
      (measure_union_null ((countable_range _).measure_zero volume) (measure_iUnion_null hz'))
    exact not_lt_zero (hZ ▸ hg)

def RawGraphAvailabilityEquality (μ : Measure ℝ) : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (f : ℝ→Y) (C : Set (ℝ×Y)), MeasurableSet C →
    (⨆ ρ : rawGraphFamily μ f,ρ.val C) =
    ⨆ ρ : {ρ | ρ∈rawGraphFamily μ f ∧ AffineExtremeLift (rawGraphFamily μ f) ρ},ρ.val C

def RawGraphEverySetwiseDense (μ : Measure ℝ) : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (f : ℝ→Y),RawGraphSetwiseDense μ f

def RawGraphEveryPartitionPurifies (μ : Measure ℝ) : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (f : ℝ→Y) (θ : Measure (ℝ×Y)), θ∈rawGraphFamily μ f →
    ∀ P : MeasureCellPartition (univ : Set (ℝ×Y)) ℕ,
      ∃ ρ∈rawGraphFamily μ f, AffineExtremeLift (rawGraphFamily μ f) ρ ∧
        ∀ n,ρ (P.cells n)=θ (P.cells n)

def RawGraphUniqueExtremeSingleton (μ : Measure ℝ) : Prop :=
  ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (f : ℝ→Y) (ρ : Measure (ℝ×Y)), ρ∈rawGraphFamily μ f →
      AffineExtremeLift (rawGraphFamily μ f) ρ →
      (∀ η∈rawGraphFamily μ f,AffineExtremeLift (rawGraphFamily μ f) η→η=ρ) →
      ∀ θ∈rawGraphFamily μ f,θ=ρ

theorem rawGraph_printed_GN_equivalences :
    (rawGraphAllJointNull uniformReal ℝ ↔ rawProductGraphNull uniformReal) ∧
    (rawGraphAllJointNull uniformReal ℝ ↔ RawGraphAvailabilityEquality uniformReal) ∧
    (rawGraphAllJointNull uniformReal ℝ ↔ RawGraphEverySetwiseDense uniformReal) ∧
    (rawGraphAllJointNull uniformReal ℝ ↔ RawGraphEveryPartitionPurifies uniformReal) ∧
    (rawGraphAllJointNull uniformReal ℝ ↔ RawGraphUniqueExtremeSingleton uniformReal) := by
  have hforward : rawGraphAllJointNull uniformReal ℝ → rawProductGraphNull uniformReal := by
    intro h A hA hz
    refine h A (fun x=>(hA x).countable) hz _ ?_
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hreverse : RawGraphUniqueExtremeSingleton uniformReal → rawGraphAllJointNull uniformReal ℝ := by
    intro h
    apply rawProductGraphNull_all_joint
    by_contra H
    obtain ⟨f,ρ₀,ρ₁,h₀,h₁,hne,he,hu⟩ := rawProductGraphNull_failure_unique_extreme H
    exact hne (h f ρ₀ h₀ he hu ρ₁ h₁)
  have hPQ : RawGraphEveryPartitionPurifies uniformReal→RawGraphEverySetwiseDense uniformReal := by
    intro h Y _ _ _ f
    exact rawGraph_countable_purification_implies_setwise_density uniformReal f (h f)
  have hQU : RawGraphEverySetwiseDense uniformReal→RawGraphUniqueExtremeSingleton uniformReal := by
    intro h Y _ _ _ f ρ hρ he hu
    exact rawGraph_setwise_density_implies_unique_extreme_singleton uniformReal f (h f) ρ hρ he hu
  have hAP : RawGraphAvailabilityEquality uniformReal→RawGraphUniqueExtremeSingleton uniformReal := by
    intro h Y _ _ _ f ρ hρ he hu θ hθ
    have up (σ : Measure (ℝ×Y)) (hσ : σ∈rawGraphFamily uniformReal f)
        (C : Set (ℝ×Y)) (mC : MeasurableSet C) : σ C≤ρ C := by
      have h := h f C mC
      have heq : (⨆ η : {η | η∈rawGraphFamily uniformReal f ∧
          AffineExtremeLift (rawGraphFamily uniformReal f) η},η.val C)≤ρ C :=
        iSup_le fun η=>by rw [hu η.val η.prop.1 η.prop.2]
      exact ((le_iSup (fun η : rawGraphFamily uniformReal f=>η.val C) ⟨σ,hσ⟩).trans_eq h).trans heq
    have hle : θ≤ρ := Measure.le_iff.mpr (up θ hθ)
    have hm : θ.map Prod.fst=ρ.map Prod.fst := hθ.2.trans hρ.2.symm
    have hU := congrArg (fun ν : Measure ℝ=>ν univ) hm
    change (θ.map Prod.fst) univ=(ρ.map Prod.fst) univ at hU
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,Measure.map_apply measurable_fst MeasurableSet.univ,
      preimage_univ] at hU
    have hρU := congrArg (fun ν : Measure ℝ=>ν univ) hρ.2
    change (ρ.map Prod.fst) univ=uniformReal univ at hρU
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at hρU
    let _ : IsFiniteMeasure ρ := ⟨hρU ▸ measure_lt_top uniformReal univ⟩
    let _ : IsFiniteMeasure θ := isFiniteMeasure_of_le _ hle
    exact Measure.eq_of_le_of_measure_univ_eq hle hU
  have hGA : rawGraphAllJointNull uniformReal ℝ→RawGraphAvailabilityEquality uniformReal := by
    intro h Y _ _ _ f C mC
    by_cases hn : (rawGraphFamily uniformReal f).Nonempty
    · obtain ⟨g,V,_,_,hm,he,hV,hU⟩ := rawGraphFamily_GN_maximizing_extreme uniformReal f
        (rawGraphAllJointNull_other_standardBorel uniformReal h) hn C mC
      have hVal := hV univ MeasurableSet.univ
      simp only [preimage_univ,inter_univ,univ_inter] at hVal
      apply le_antisymm
      · apply iSup_le
        intro ρ
        have H := hU ρ.val ρ.prop univ MeasurableSet.univ
        simp only [preimage_univ,inter_univ,univ_inter] at H
        exact (H.trans_eq hVal.symm).trans (le_iSup (fun σ : {σ : Measure (ℝ×Y) | σ∈rawGraphFamily uniformReal f ∧ AffineExtremeLift (rawGraphFamily uniformReal f) σ}=>σ.val C) ⟨_,hm,he⟩)
      · exact iSup_le (fun ρ=>le_iSup (fun η : rawGraphFamily uniformReal f=>η.val C) ⟨ρ.val,ρ.prop.1⟩)
    · have hnil : IsEmpty (rawGraphFamily uniformReal f) := ⟨fun x=>hn ⟨x.val,x.prop⟩⟩
      have hnilE : IsEmpty {ρ | ρ∈rawGraphFamily uniformReal f ∧ AffineExtremeLift (rawGraphFamily uniformReal f) ρ} :=
        ⟨fun x=>hn ⟨x.val,x.prop.1⟩⟩
      simp
  have hGP : rawGraphAllJointNull uniformReal ℝ→RawGraphEveryPartitionPurifies uniformReal := by
    intro h Y _ _ _ f θ hθ C
    exact rawGraphFamily_GN_exact_countable_purification uniformReal uniformReal_eventAtomless f
      (rawGraphAllJointNull_other_standardBorel uniformReal h) θ hθ C
  exact ⟨⟨hforward,rawProductGraphNull_all_joint⟩,⟨hGA,hreverse.comp hAP⟩,
    ⟨hPQ.comp hGP,hreverse.comp hQU⟩,⟨hGP,hreverse.comp (hQU.comp hPQ)⟩,
    ⟨hQU.comp (hPQ.comp hGP),hreverse⟩⟩

#print axioms positiveContinuousAgreementOnUnit_iff_real
#print axioms rawGraph_printed_GN_equivalences
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Function Filter MeasurableSpace
open scoped ENNReal Classical
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureExtensions
noncomputable section
set_option maxHeartbeats 1300000
variable {X Y : Type*} [mx : MeasurableSpace X] [MeasurableSpace Y]

@[instance_reducible] def rawGraphSigma (f : X→Y) : MeasurableSpace X :=
  (inferInstance : MeasurableSpace (X×Y)).comap (fun x=>(x,f x))

def RawExtensionFamily (μ : Measure X) (m' : MeasurableSpace X) : Set (@Measure X m') :=
  {ρ | @Measure.map X X m' mx id ρ=μ}

theorem rawGraphSigma_measurable (f : X→Y) :
    @Measurable X (X×Y) (rawGraphSigma f) inferInstance (fun x=>(x,f x)) :=
  comap_measurable _

theorem rawGraphSigma_base_measurable (f : X→Y) :
    @Measurable X X (rawGraphSigma f) mx id :=
  measurable_fst.comp (rawGraphSigma_measurable f)

theorem rawGraphSigma_graph_map_extension (μ : Measure X) [IsFiniteMeasure μ] (f : X→Y)
    (ρ : @Measure X (rawGraphSigma f)) (hρ : ρ∈RawExtensionFamily μ (rawGraphSigma f)) :
    (@Measure.map X (X×Y) (rawGraphSigma f) inferInstance (fun x=>(x,f x)) ρ)∈rawGraphFamily μ f := by
  let i := fun x=>(x,f x)
  let θ := @Measure.map X (X×Y) (rawGraphSigma f) inferInstance i ρ
  have mi : @Measurable X (X×Y) (rawGraphSigma f) inferInstance i := rawGraphSigma_measurable f
  have hmap : θ.map Prod.fst=μ := by
    change (@Measure.map X (X×Y) (rawGraphSigma f) inferInstance i ρ).map Prod.fst=μ
    rw [Measure.map_map measurable_fst mi]
    exact hρ
  have hU := congrArg (fun ν : Measure X=>ν univ) hmap
  change (θ.map Prod.fst) univ=μ univ at hU
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at hU
  let _ : IsFiniteMeasure θ := ⟨hU ▸ measure_lt_top μ univ⟩
  refine ⟨(rawGraphBand_iff_null_avoidance f θ).2 ?_,hmap⟩
  intro C mC hC
  change (@Measure.map X (X×Y) (rawGraphSigma f) inferInstance i ρ) C=0
  rw [Measure.map_apply mi mC]
  have e : i⁻¹' C=∅ := Set.eq_empty_iff_forall_notMem.2
    (fun x hx=>Set.disjoint_left.mp hC hx ⟨x,rfl⟩)
  rw [e,measure_empty]

theorem rawGraphSigma_graph_map_injective (f : X→Y) :
    Injective (@Measure.map X (X×Y) (rawGraphSigma f) inferInstance (fun x=>(x,f x))) := by
  intro ρ η he
  apply @Measure.ext X (rawGraphSigma f) ρ η
  intro B mB
  obtain ⟨C,mC,e⟩ : ∃ C : Set (X×Y),MeasurableSet C ∧ (fun x=>(x,f x))⁻¹' C=B := mB
  have h := congrArg (fun ν : Measure (X×Y)=>ν C) he
  rw [Measure.map_apply (rawGraphSigma_measurable f) mC,
    Measure.map_apply (rawGraphSigma_measurable f) mC,e] at h
  exact h

theorem rawGraphSigma_graph_map_surjective (μ : Measure X) [IsFiniteMeasure μ] (f : X→Y)
    (θ : Measure (X×Y)) (hθ : θ∈rawGraphFamily μ f) :
    ∃ ρ : @Measure X (rawGraphSigma f), ρ∈RawExtensionFamily μ (rawGraphSigma f) ∧
      @Measure.map X (X×Y) (rawGraphSigma f) inferInstance (fun x=>(x,f x)) ρ=θ := by
  let i := fun x=>(x,f x)
  have mi : @Measurable X (X×Y) (rawGraphSigma f) inferInstance i := rawGraphSigma_measurable f
  have hmap : θ.map Prod.fst=μ := hθ.2
  have hU := congrArg (fun ν : Measure X=>ν univ) hmap
  change (θ.map Prod.fst) univ=μ univ at hU
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at hU
  let _ : IsFiniteMeasure θ := ⟨hU ▸ measure_lt_top μ univ⟩
  have h0 := (rawGraphBand_iff_null_avoidance f θ).1 hθ.1
  have repr (B : Set X) (mB : @MeasurableSet X (rawGraphSigma f) B) :
      ∃ C : Set (X×Y),MeasurableSet C ∧ i⁻¹' C=B := mB
  let Q (B : Set X) (mB : @MeasurableSet X (rawGraphSigma f) B) := (repr B mB).choose
  have mQ (B : Set X) (mB : @MeasurableSet X (rawGraphSigma f) B) : MeasurableSet (Q B mB) :=
    (repr B mB).choose_spec.1
  have eqQ (B : Set X) (mB : @MeasurableSet X (rawGraphSigma f) B) : i⁻¹' (Q B mB)=B :=
    (repr B mB).choose_spec.2
  have hNull {C : Set (X×Y)} (mC : MeasurableSet C) (e : i⁻¹' C=∅) : θ C=0 := by
    apply h0 C mC
    refine Set.disjoint_left.mpr ?_
    rintro _ hx ⟨y,rfl⟩
    have he : y∈i⁻¹' C := hx
    rw [e] at he
    exact he.elim
  have hRep {C D : Set (X×Y)} (mC : MeasurableSet C) (mD : MeasurableSet D)
      (e : i⁻¹' C=i⁻¹' D) : θ C=θ D := by
    apply measure_congr
    apply (ae_le_set.mpr ?_).antisymm (ae_le_set.mpr ?_)
    · exact hNull (mC.diff mD) (by rw [preimage_sdiff,e,Set.sdiff_self])
    · exact hNull (mD.diff mC) (by rw [preimage_sdiff,e,Set.sdiff_self])
  let v (B : Set X) (mB : @MeasurableSet X (rawGraphSigma f) B) := θ (Q B mB)
  have hv0 : v ∅ (@MeasurableSet.empty X (rawGraphSigma f))=0 :=
    hNull (mQ ∅ (@MeasurableSet.empty X (rawGraphSigma f)))
      (eqQ ∅ (@MeasurableSet.empty X (rawGraphSigma f)))
  have hvU {B : ℕ→Set X} (mB : ∀ i,@MeasurableSet X (rawGraphSigma f) (B i))
      (hd : Pairwise (Disjoint on B)) :
      v (⋃ i,B i) (@MeasurableSet.iUnion X _ (rawGraphSigma f) _ _ mB)=∑' i,v (B i) (mB i) := by
    let C (n : ℕ) := Q (B n) (mB n)
    have me (n : ℕ) : MeasurableSet (C n) := mQ (B n) (mB n)
    have eC (n : ℕ) : i⁻¹' C n=B n := eqQ (B n) (mB n)
    let mU := @MeasurableSet.iUnion X _ (rawGraphSigma f) _ _ mB
    have hDis : Pairwise (AEDisjoint θ on C) := by
      intro i j hn
      apply hNull ((me i).inter (me j))
      rw [preimage_inter,eC i,eC j,disjoint_iff_inter_eq_empty.mp (hd hn)]
    have eq : i⁻¹' (Q (⋃ i,B i) mU)=i⁻¹' (⋃ n,C n) := by
      rw [eqQ _ mU,preimage_iUnion]
      simp_rw [eC]
    exact (hRep (mQ _ mU) (MeasurableSet.iUnion me) eq).trans
      (measure_iUnion₀ hDis (fun n=>(me n).nullMeasurableSet))
  let ρ : @Measure X (rawGraphSigma f) := @Measure.ofMeasurable X (rawGraphSigma f) v hv0 (@hvU)
  have hn : @Measure.map X (X×Y) (rawGraphSigma f) inferInstance i ρ=θ := by
    apply Measure.ext
    intro C mC
    rw [Measure.map_apply mi mC]
    change @Measure.ofMeasurable X (rawGraphSigma f) v hv0 (@hvU) (i⁻¹' C)=θ C
    rw [@Measure.ofMeasurable_apply X (rawGraphSigma f) v hv0 (@hvU) _ (mi mC)]
    exact hRep (mQ _ (mi mC)) mC (eqQ _ (mi mC))
  refine ⟨ρ,?_,hn⟩
  change @Measure.map X X (rawGraphSigma f) mx id ρ=μ
  rw [←hmap,←hn,Measure.map_map measurable_fst mi]
  rfl

theorem rawGraphSigma_extreme_iff (μ : Measure X) [IsFiniteMeasure μ] (f : X→Y)
    (ρ : @Measure X (rawGraphSigma f)) (hρ : ρ∈RawExtensionFamily μ (rawGraphSigma f)) :
    @AffineExtremeLift X (rawGraphSigma f) (RawExtensionFamily μ (rawGraphSigma f)) ρ ↔
      AffineExtremeLift (rawGraphFamily μ f)
        (@Measure.map X (X×Y) (rawGraphSigma f) inferInstance (fun x=>(x,f x)) ρ) := by
  let i := fun x=>(x,f x)
  let T := @Measure.map X (X×Y) (rawGraphSigma f) inferInstance i
  have mi : @Measurable X (X×Y) (rawGraphSigma f) inferInstance i := rawGraphSigma_measurable f
  have hT (a c : ℝ≥0∞) (ξ η : @Measure X (rawGraphSigma f)) :
      T (a • ξ+c • η)=a • T ξ+c • T η := by
    change @Measure.map X (X×Y) (rawGraphSigma f) inferInstance i (a • ξ+c • η)=_
    rw [Measure.map_add _ _ mi,Measure.map_smul (hf:=mi.aemeasurable),Measure.map_smul (hf:=mi.aemeasurable)]
  constructor
  · intro h σ hσ τ hτ a b ha hb hs he
    obtain ⟨ξ,hξ,rfl⟩ := rawGraphSigma_graph_map_surjective μ f σ hσ
    obtain ⟨η,hη,rfl⟩ := rawGraphSigma_graph_map_surjective μ f τ hτ
    have e : a • ξ+b • η=ρ :=
      rawGraphSigma_graph_map_injective f ((hT a b ξ η).trans he)
    obtain ⟨rfl,rfl⟩ := h ξ hξ η hη a b ha hb hs e
    exact ⟨rfl,rfl⟩
  · intro h σ hσ τ hτ a b ha hb hs he
    have hσ' := rawGraphSigma_graph_map_extension μ f σ hσ
    have hτ' := rawGraphSigma_graph_map_extension μ f τ hτ
    have e : a • T σ+b • T τ=T ρ := (hT a b σ τ).symm.trans (congrArg T he)
    obtain ⟨eσ,eτ⟩ := h (T σ) hσ' (T τ) hτ' a b ha hb hs e
    exact ⟨rawGraphSigma_graph_map_injective f eσ,rawGraphSigma_graph_map_injective f eτ⟩

theorem rawGraphSigma_base_le (f : X→Y) : mx≤rawGraphSigma f := by
  have h := measurable_iff_comap_le.mp (rawGraphSigma_base_measurable f)
  simpa only [MeasurableSpace.comap_id] using h

theorem rawGraphSigma_countably_generated [CountablyGenerated X] [CountablyGenerated Y]
    (f : X→Y) : @CountablyGenerated X (rawGraphSigma f) :=
  CountablyGenerated.comap _

theorem rawGraphSigma_realizes_countable_enlargement
    (m' : MeasurableSpace X) (h : mx≤m') (hC : @CountablyGenerated X m') :
    ∃ f : X→ℕ→Bool,@rawGraphSigma X (ℕ→Bool) mx inferInstance f=m' := by
  let f := @mapNatBool X m' hC
  refine ⟨f,le_antisymm ?_ ?_⟩
  · have hm : @Measurable X X m' mx id := measurable_iff_comap_le.2 (by simpa only [MeasurableSpace.comap_id] using h)
    have mp : @Measurable X (X×(ℕ→Bool)) m'
        (@Prod.instMeasurableSpace X (ℕ→Bool) mx inferInstance) (fun x=>(x,f x)) :=
      hm.prodMk (@measurable_mapNatBool X m' hC)
    exact measurable_iff_comap_le.mp mp
  · have hgen := @generateFrom_natGeneratingSequence X m' hC
    rw [←hgen]
    apply generateFrom_le
    rintro B ⟨n,rfl⟩
    let C : Set (X×(ℕ→Bool)) := {z | z.2 n=true}
    have mp₀ : @Measurable (X×(ℕ→Bool)) (ℕ→Bool)
        (@Prod.instMeasurableSpace X (ℕ→Bool) mx inferInstance) inferInstance Prod.snd := measurable_snd
    have mC : @MeasurableSet (X×(ℕ→Bool))
        (@Prod.instMeasurableSpace X (ℕ→Bool) mx inferInstance) C :=
      measurableSet_eq_fun ((measurable_pi_apply n).comp mp₀) measurable_const
    refine ⟨C,mC,?_⟩
    ext x
    change decide (x∈@natGeneratingSequence X m' hC n)=true ↔ _
    simp

#print axioms rawGraphSigma_realizes_countable_enlargement

#print axioms rawGraphSigma_extreme_iff
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory Set Filter Function MeasurableSpace
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal Classical
namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureExtensions
noncomputable section
set_option maxHeartbeats 1450000

abbrev RawRealBase : MeasurableSpace ℝ := inferInstance

def printedEveryCountablyGeneratedExtensionHasExtreme : Prop :=
  ∀ m : MeasurableSpace ℝ, RawRealBase≤m → @CountablyGenerated ℝ m →
    ∃ ρ : @Measure ℝ m, ρ∈@RawExtensionFamily ℝ RawRealBase uniformReal m ∧
      @AffineExtremeLift ℝ m (@RawExtensionFamily ℝ RawRealBase uniformReal m) ρ

def printedGraphSquare : Prop :=
  ∃ m : MeasurableSpace ℝ, RawRealBase≤m ∧ @CountablyGenerated ℝ m ∧
    (@RawExtensionFamily ℝ RawRealBase uniformReal m).Nonempty ∧
    ∀ ρ∈@RawExtensionFamily ℝ RawRealBase uniformReal m,
      ¬ @AffineExtremeLift ℝ m (@RawExtensionFamily ℝ RawRealBase uniformReal m) ρ

theorem printed_positive_continuous_agreement_iff_extreme_enlargement :
    positiveContinuousAgreementOnReal ↔ printedEveryCountablyGeneratedExtensionHasExtreme := by
  constructor
  · intro hp m hm hC
    let _ : MeasurableSpace ℝ := RawRealBase
    have hW := positiveBorelAgreementOnUnit_iff_continuous.2
      (positiveContinuousAgreementOnUnit_iff_real.2 hp)
    obtain ⟨f,hf⟩ := @rawGraphSigma_realizes_countable_enlargement ℝ RawRealBase m hm hC
    obtain ⟨g,mg,hg⟩ := positiveBorelAgreementOnUnit_full_selector hW f
    let θ := uniformReal.map fun x=>(x,g x)
    have hθ : θ∈rawGraphFamily uniformReal f :=
      (raw_graph_law_actual_membership uniformReal f g mg).2 (hg.trans measure_univ.symm)
    have he : AffineExtremeLift (rawGraphFamily uniformReal f) θ :=
      (rawGraphFamily_extreme_is_borel_selector uniformReal f θ hθ).2 ⟨g,mg,rfl,hg.trans measure_univ.symm⟩
    obtain ⟨ρ,hρ,hφ⟩ := rawGraphSigma_graph_map_surjective uniformReal f θ hθ
    have hr := (rawGraphSigma_extreme_iff uniformReal f ρ hρ).2 (hφ.symm ▸ he)
    exact hf ▸ ⟨ρ,hρ,hr⟩
  · intro h
    apply positiveContinuousAgreementOnUnit_iff_real.1
    apply positiveBorelAgreementOnUnit_iff_continuous.1
    apply positiveBorelAgreementOnUnit_iff_extreme_graphs.2
    intro f
    obtain ⟨ρ,hρ,he⟩ := h (rawGraphSigma f) (rawGraphSigma_base_le f) (rawGraphSigma_countably_generated f)
    exact ⟨_,rawGraphSigma_graph_map_extension uniformReal f ρ hρ,
      (rawGraphSigma_extreme_iff uniformReal f ρ hρ).1 he⟩

theorem printed_graph_square_iff_failure :
    printedGraphSquare ↔
      ¬positiveContinuousAgreementOnReal ∧ ¬rawGraphAllJointNull uniformReal ℝ := by
  constructor
  · rintro ⟨m,hm,hC,⟨ρ,hρ⟩,hNo⟩
    let _ : MeasurableSpace ℝ := RawRealBase
    constructor
    · intro h
      obtain ⟨τ,hτ,he⟩ := printed_positive_continuous_agreement_iff_extreme_enlargement.1 h m hm hC
      exact hNo τ hτ he
    · intro h
      obtain ⟨f,hf⟩ := @rawGraphSigma_realizes_countable_enlargement ℝ RawRealBase m hm hC
      subst m
      let θ := @Measure.map ℝ (ℝ×(ℕ→Bool)) (rawGraphSigma f) inferInstance (fun x=>(x,f x)) ρ
      have hθ : θ∈rawGraphFamily uniformReal f := rawGraphSigma_graph_map_extension uniformReal f ρ hρ
      obtain ⟨_,_,_,_,ht,he,_,_⟩ := rawGraphFamily_GN_maximizing_extreme uniformReal f
        (rawGraphAllJointNull_other_standardBorel uniformReal h) ⟨θ,hθ⟩ univ MeasurableSet.univ
      obtain ⟨τ,hτ,hφ⟩ := rawGraphSigma_graph_map_surjective uniformReal f _ ht
      exact hNo τ hτ ((rawGraphSigma_extreme_iff uniformReal f τ hτ).2 (hφ.symm ▸ he))
  · rintro ⟨hW,hG⟩
    have hb : ¬positiveBorelAgreementOnUnit :=
      fun h=>hW (positiveContinuousAgreementOnUnit_iff_real.1
        (positiveBorelAgreementOnUnit_iff_continuous.1 h))
    obtain ⟨f,⟨θ,hθ⟩,hNo⟩ := rawGraph_square_iff_both_fail.2 ⟨hb,hG⟩
    obtain ⟨ρ,hρ,_⟩ := rawGraphSigma_graph_map_surjective uniformReal f θ hθ
    refine ⟨rawGraphSigma f,rawGraphSigma_base_le f,rawGraphSigma_countably_generated f,⟨ρ,hρ⟩,?_⟩
    intro τ hτ he
    exact hNo _ (rawGraphSigma_graph_map_extension uniformReal f τ hτ)
      ((rawGraphSigma_extreme_iff uniformReal f τ hτ).1 he)

theorem printed_graph_alternatives_full :
    (rawGraphAllJointNull uniformReal ℝ ↔ rawProductGraphNull uniformReal) ∧
    (rawGraphAllJointNull uniformReal ℝ ↔ RawGraphAvailabilityEquality uniformReal) ∧
    (rawGraphAllJointNull uniformReal ℝ ↔ RawGraphEverySetwiseDense uniformReal) ∧
    (rawGraphAllJointNull uniformReal ℝ ↔ RawGraphEveryPartitionPurifies uniformReal) ∧
    (rawGraphAllJointNull uniformReal ℝ ↔ RawGraphUniqueExtremeSingleton uniformReal) ∧
    (positiveContinuousAgreementOnReal ↔ printedEveryCountablyGeneratedExtensionHasExtreme) ∧
    (printedGraphSquare ↔
      ¬positiveContinuousAgreementOnReal ∧ ¬rawGraphAllJointNull uniformReal ℝ) :=
  ⟨rawGraph_printed_GN_equivalences.1,rawGraph_printed_GN_equivalences.2.1,
    rawGraph_printed_GN_equivalences.2.2.1,rawGraph_printed_GN_equivalences.2.2.2.1,
    rawGraph_printed_GN_equivalences.2.2.2.2,
    printed_positive_continuous_agreement_iff_extreme_enlargement,printed_graph_square_iff_failure⟩

#print axioms printed_graph_alternatives_full
end
end InvariantsAndUniversality.MeasureGeometry

open MeasureTheory ProbabilityTheory Set Filter Function
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option maxHeartbeats 1250000

abbrev openUniformUnit := Ioo (0:ℝ) 1
abbrev openUniformSquare := openUniformUnit ×ˢ openUniformUnit

def literalIntervalProductGraphNull : Prop :=
  ∀ A : Set (ℝ×ℝ), A⊆openUniformSquare →
    (∀ x,(Prod.mk x ⁻¹' A).Subsingleton) →
    (∀ g : ℝ→ℝ,Measurable g→uniformReal (rawGraphTrace A g)=0) →
    (uniformReal.prod uniformReal) A=0

def literalIntervalAllJointGraphNull : Prop :=
  ∀ A : Set (ℝ×ℝ), A⊆openUniformSquare → rawCountableSections A →
    (∀ g : ℝ→ℝ,Measurable g→uniformReal (rawGraphTrace A g)=0) →
    ∀ θ : Measure (ℝ×ℝ), θ.fst=uniformReal →
      θ ((Prod.snd : ℝ×ℝ→ℝ)⁻¹' openUniformUnitᶜ)=0 → θ A=0

theorem openUniformUnit_compl_zero : uniformReal openUniformUnitᶜ=0 := by
  unfold uniformReal
  rw [Measure.restrict_apply' measurableSet_Ioo,compl_inter_self,measure_empty]

theorem literalIntervalProductGraphNull_iff : literalIntervalProductGraphNull ↔ rawProductGraphNull uniformReal := by
  constructor
  · intro h A hA hT
    let P := uniformReal.prod uniformReal
    let B := A∩openUniformSquare
    have hB : P B=0 := h B inter_subset_right
      (fun x _ hy _ hz=>hA x hy.1 hz.1)
      (fun g mg=>measure_mono_null (preimage_mono inter_subset_left) (hT g mg))
    have hn : P openUniformSquareᶜ=0 := by
      have hν : ∀ᵐ x ∂uniformReal,x∈openUniformUnit := ae_iff.mpr openUniformUnit_compl_zero
      exact ae_iff.mp ((Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).2 (by
        filter_upwards [hν] with x hx
        filter_upwards [hν] with y hy
        exact ⟨hx,hy⟩))
    exact (measure_inter_add_sdiff (μ:=P) A (measurableSet_Ioo.prod measurableSet_Ioo)).symm.trans
      (by rw [hB,measure_mono_null (fun _ hx=>hx.2) hn,zero_add])
  · intro h A _ hA hT
    exact h A hA hT

def realOpenUnitEmbed (x : ℝ) : ℝ := Real.exp x / (1+Real.exp x)

theorem realOpenUnitEmbed_measurableEmbedding : MeasurableEmbedding realOpenUnitEmbed := by
  have m : Measurable (fun x : ℝ=>Real.exp x / (1+Real.exp x)) :=
    Real.continuous_exp.measurable.div (measurable_const.add Real.continuous_exp.measurable)
  apply m.measurableEmbedding
  intro x y h
  apply Real.exp_injective
  have hx : 1+Real.exp x≠0 := by positivity
  have hy : 1+Real.exp y≠0 := by positivity
  have h' := (div_eq_div_iff hx hy).1 h
  nlinarith

theorem realOpenUnitEmbed_mem (x : ℝ) : realOpenUnitEmbed x∈openUniformUnit := by
  unfold realOpenUnitEmbed
  exact ⟨by positivity,(div_lt_one (by positivity)).2 (by linarith)⟩

theorem literalIntervalAllJointGraphNull_iff :
    literalIntervalAllJointGraphNull ↔ rawGraphAllJointNull uniformReal ℝ := by
  constructor
  · intro h A hA hT θ hθ
    change θ.fst=uniformReal at hθ
    have hbase : θ (Prod.fst⁻¹' openUniformUnitᶜ)=0 := by
      rw [←Measure.map_apply measurable_fst measurableSet_Ioo.compl]
      change θ.fst _=0
      rw [hθ,openUniformUnit_compl_zero]
    let B := A∩(Prod.fst⁻¹' openUniformUnit)
    have hBA : θ A=θ B := by
      rw [←measure_inter_add_sdiff A (measurable_fst measurableSet_Ioo),show θ (A\Prod.fst⁻¹' openUniformUnit)=0
        from measure_mono_null (fun _ hx=>hx.2) hbase,add_zero]
    let e := realOpenUnitEmbed
    have me : MeasurableEmbedding e := realOpenUnitEmbed_measurableEmbedding
    let E (z : ℝ×ℝ) := (z.1,e z.2)
    let C := E '' B
    have mE : MeasurableEmbedding E := (MeasurableEmbedding.id).prodMap me
    have hC : C⊆openUniformSquare := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨hz.2,realOpenUnitEmbed_mem z.2⟩
    have hCy (x : ℝ) : (Prod.mk x⁻¹' C)⊆e '' (Prod.mk x⁻¹' A) := by
      rintro y ⟨z,hz,hz'⟩
      have hx : z.1=x := congrArg Prod.fst hz'
      exact ⟨z.2,by change (x,z.2)∈A; simpa only [←hx,Prod.eta] using hz.1,congrArg Prod.snd hz'⟩
    have hCount : rawCountableSections C := fun x=>((hA x).image e).mono (hCy x)
    have hCT (g : ℝ→ℝ) (mg : Measurable g) :
        uniformReal (rawGraphTrace C g)=0 := by
      apply measure_mono_null ?_ (hT (me.invFun ∘ g) (me.measurable_invFun.comp mg))
      intro x hx
      obtain ⟨p,hp,he⟩ := hx
      have he₁ : p.1=x := congrArg Prod.fst he
      have he₂ : e p.2=g x := congrArg Prod.snd he
      have he₃ : (x,me.invFun (g x))=p := Prod.ext he₁.symm (by rw [←he₂,me.leftInverse_invFun])
      change (x,me.invFun (g x))∈A
      rw [he₃]
      exact hp.1
    have hμ : (θ.map E).fst=uniformReal := by
      change (θ.map E).map Prod.fst=uniformReal
      rw [Measure.map_map measurable_fst mE.measurable]
      exact hθ
    have hSec : (θ.map E) (Prod.snd⁻¹' openUniformUnitᶜ)=0 := by
      rw [Measure.map_apply mE.measurable (measurable_snd measurableSet_Ioo.compl)]
      have e0 : E⁻¹' (Prod.snd⁻¹' openUniformUnitᶜ)=∅ :=
        Set.eq_empty_iff_forall_notMem.2 (fun z hz=>hz (realOpenUnitEmbed_mem z.2))
      rw [e0,measure_empty]
    have he := h C hC hCount hCT (θ.map E) hμ hSec
    rw [mE.map_apply θ C,show E⁻¹' C=B from mE.injective.preimage_image B] at he
    exact hBA.trans he
  · intro h A _ hA hT θ hθ _
    exact h A hA hT θ hθ

def rawIntervalTraceNullByActualSelectors (A : Set (ℝ×ℝ)) : Prop :=
  ∀ g : ↥openUniformUnit→↥openUniformUnit, Measurable g →
    uniformReal {x | ∃ hx : x∈openUniformUnit,(x,(g ⟨x,hx⟩).val)∈A}=0

theorem interval_borel_trace_tests_iff (A : Set (ℝ×ℝ)) (hA : A⊆openUniformSquare) :
    (∀ g : ℝ→ℝ,Measurable g→uniformReal (rawGraphTrace A g)=0) ↔
    rawIntervalTraceNullByActualSelectors A := by
  classical
  let x₀ : ↥openUniformUnit := ⟨1/2,by constructor <;> norm_num⟩
  let _ : Nonempty ↥openUniformUnit := ⟨x₀⟩
  let E : MeasurableEmbedding (Subtype.val : ↥openUniformUnit→ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioo
  constructor
  · intro h g mg
    let u (x : ℝ) := (g (E.invFun x)).val
    have mu : Measurable u := measurable_subtype_coe.comp (mg.comp E.measurable_invFun)
    apply measure_mono_null ?_ (h u mu)
    rintro x ⟨hx,hy⟩
    change (x,u x)∈A
    have ee := E.leftInverse_invFun (⟨x,hx⟩ : ↥openUniformUnit)
    change E.invFun x=⟨x,hx⟩ at ee
    simpa only [u,ee] using hy
  · intro h g mg
    let w (x : ↥openUniformUnit) := if g x.val∈openUniformUnit then g x.val else x₀.val
    have hw : Measurable w :=
      Measurable.ite ((mg.comp measurable_subtype_coe) measurableSet_Ioo)
        (mg.comp measurable_subtype_coe) measurable_const
    have hmem (x : ↥openUniformUnit) : w x∈openUniformUnit := by
      by_cases hx : g x.val∈openUniformUnit
      · simp only [w,ite_eq_left hx,hx]
      · simp only [w,ite_eq_right hx,x₀.prop]
    let v (x : ↥openUniformUnit) : ↥openUniformUnit := ⟨w x,hmem x⟩
    have mv : Measurable v := hw.subtype_mk
    apply measure_mono_null ?_ (h v mv)
    intro x hx
    have hh : (x,g x)∈openUniformSquare := hA hx
    refine ⟨hh.1,?_⟩
    change (x,g x)∈A at hx
    change (x,w ⟨x,hh.1⟩)∈A
    simpa only [w,ite_eq_left hh.2] using hx

theorem printed_graph_alternatives_literal_interval :
    (literalIntervalAllJointGraphNull ↔ literalIntervalProductGraphNull) ∧
    (literalIntervalAllJointGraphNull ↔ RawGraphAvailabilityEquality uniformReal) ∧
    (literalIntervalAllJointGraphNull ↔ RawGraphEverySetwiseDense uniformReal) ∧
    (literalIntervalAllJointGraphNull ↔ RawGraphEveryPartitionPurifies uniformReal) ∧
    (literalIntervalAllJointGraphNull ↔ RawGraphUniqueExtremeSingleton uniformReal) ∧
    (positiveContinuousAgreementOnReal ↔ printedEveryCountablyGeneratedExtensionHasExtreme) ∧
    (printedGraphSquare ↔ ¬positiveContinuousAgreementOnReal ∧ ¬literalIntervalAllJointGraphNull) := by
  obtain ⟨hG,hA,hD,hP,hU,hW,hS⟩ := printed_graph_alternatives_full
  have e := literalIntervalAllJointGraphNull_iff
  exact ⟨e.trans (hG.trans literalIntervalProductGraphNull_iff.symm),e.trans hA,
    e.trans hD,e.trans hP,e.trans hU,hW,hS.trans (and_congr_right fun _=>not_congr e.symm)⟩

#print axioms printed_graph_alternatives_literal_interval
#print axioms interval_borel_trace_tests_iff

#print axioms literalIntervalProductGraphNull_iff
#print axioms literalIntervalAllJointGraphNull_iff
end
end InvariantsAndUniversality.MeasureGeometry
