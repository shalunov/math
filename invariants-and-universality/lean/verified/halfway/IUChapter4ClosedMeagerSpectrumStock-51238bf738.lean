import IUHeadlineFiberCanonizationClosedStock
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.PiNat

section
namespace InvariantsUniversality.Chapter4.MeagerSpectrum
open Set Filter TopologicalSpace Topology MeasureTheory Function

/-- A simultaneous dense Gδ carrier for continuity with the ORIGINAL
    topology. No topology refinement form of Lusin is substituted. -/
theorem continuousOn_denseGdelta_of_open_preimage_BP
    {X Y : Type*} [TopologicalSpace X] [BaireSpace X] [TopologicalSpace Y] [SecondCountableTopology Y]
    (f : X→Y) (h : ∀ U : Set Y,IsOpen U → BaireMeasurableSet (f ⁻¹' U)) :
    ∃ C : Set X, IsGδ C ∧ Dense C ∧ ContinuousOn f C := by
  obtain ⟨B,hB,_,hBasis⟩ := exists_countable_basis Y
  let _ : Countable B := hB.to_subtype
  choose U hU he using fun b : B => (h b.val (hBasis.isOpen b.property)).residualEq_isOpen
  have E : ∀ᶠ x in residual X, ∀ b : B, x∈f ⁻¹' b.val ↔ x∈U b :=
    eventually_countable_forall.mpr (fun b => eventuallyEqSet_iff.mp (he b))
  obtain ⟨C,hC,dC,hE⟩ := eventually_residual.mp E
  refine ⟨C,hC,dC,continuousOn_iff_continuous_domRestrict.mpr (hBasis.continuous_iff.mpr ?_)⟩
  intro b hb
  let q : B := ⟨b,hb⟩
  have heq : (C.domRestrict f) ⁻¹' b = (Subtype.val : C→X) ⁻¹' U q := by
    ext x
    exact hE x.val x.property q
  rw [heq]
  exact (hU q).preimage continuous_subtype_val

def saturatedComparator {X : Type*} {S : Set X} (P : X→X→Prop) (K : S→S→Prop)
    (x y : X) : Prop :=
  P x y ∨ ∃ u v : S, P x u.val ∧ K u v ∧ P v.val y

/-- Extend exactly from the prescribed injective carrier, without selecting
    representatives on its P-saturation or requiring every raw class to meet it. -/
theorem saturatedComparator_extension {X : Type*} {S : Set X} {P : X→X→Prop} {K : S→S→Prop}
    (hP : Equivalence P) (hK : Equivalence K)
    (hle : ∀ u v : S,P u.val v.val → K u v) :
    Equivalence (saturatedComparator P K) ∧
      (∀ x y,P x y → saturatedComparator P K x y) ∧
      (∀ u v : S,saturatedComparator P K u.val v.val ↔ K u v) := by
  refine ⟨⟨fun x => Or.inl (hP.refl x),?_,?_⟩,fun _ _ => Or.inl,?_⟩
  · rintro x y (h|⟨u,v,hx,hu,hy⟩)
    · exact Or.inl (hP.symm h)
    · exact Or.inr ⟨v,u,hP.symm hy,hK.symm hu,hP.symm hx⟩
  · rintro x y z (h|⟨u,v,hx,hu,hy⟩) (h'|⟨r,s,hy',hr,hz⟩)
    · exact Or.inl (hP.trans h h')
    · exact Or.inr ⟨r,s,hP.trans h hy',hr,hz⟩
    · exact Or.inr ⟨u,v,hx,hu,hP.trans hy h'⟩
    · exact Or.inr ⟨u,s,hx,hK.trans hu (hK.trans (hle v r (hP.trans hy hy')) hr),hz⟩
  · intro u v
    constructor
    · rintro (h|⟨p,q,hu,hp,hv⟩)
      · exact hle u v h
      · exact hK.trans (hle u p hu) (hK.trans hp (hle q v hv))
    · exact fun h => Or.inr ⟨u,v,hP.refl _,h,hP.refl _⟩

private theorem analytic_inter {X : Type*} [TopologicalSpace X] [T2Space X] {A B : Set X}
    (hA : AnalyticSet A) (hB : AnalyticSet B) : AnalyticSet (A∩B) := by
  let F (b : Bool) : Set X := if b then A else B
  have h := AnalyticSet.iInter (s:=F) (fun b => by cases b <;> simp [F,hA,hB])
  convert h using 1
  ext x
  simp only [mem_inter_iff,mem_iInter]
  exact ⟨fun hx b => by cases b <;> simp [F,hx.1,hx.2],fun hh => ⟨hh true,hh false⟩⟩

private theorem analytic_union {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hA : AnalyticSet A) (hB : AnalyticSet B) : AnalyticSet (A∪B) := by
  let F (b : Bool) : Set X := if b then A else B
  have h := AnalyticSet.iUnion (s:=F) (fun b => by cases b <;> simp [F,hA,hB])
  convert h using 1
  ext x
  simp only [mem_union,mem_iUnion]
  exact ⟨fun hh => hh.elim (fun hx => ⟨true,hx⟩) (fun hx => ⟨false,hx⟩),
    fun ⟨b,hb⟩ => by cases b <;> simp_all [F]⟩

theorem analytic_saturatedComparator {X : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} {P : X→X→Prop} {K : S→S→Prop}
    (mP : MeasurableSet {p : X×X | P p.1 p.2})
    (hK : AnalyticSet {p : S×S | K p.1 p.2}) :
    AnalyticSet {p : X×X | saturatedComparator P K p.1 p.2} := by
  let T : Set (X×X) := Prod.map (Subtype.val : S→X) (Subtype.val : S→X) '' {p : S×S | K p.1 p.2}
  have tA : AnalyticSet T := hK.image_of_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
  let W : Set ((X×X)×(X×X)) := {p | P p.1.1 p.2.1 ∧ p.2∈T ∧ P p.2.2 p.1.2}
  have h1 : AnalyticSet {p : (X×X)×(X×X) | P p.1.1 p.2.1} :=
    mP.analyticSet.preimage ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have h2 : AnalyticSet {p : (X×X)×(X×X) | p.2∈T} :=
    tA.preimage continuous_snd
  have h3 : AnalyticSet {p : (X×X)×(X×X) | P p.2.2 p.1.2} :=
    mP.analyticSet.preimage ((continuous_snd.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst))
  have wA : AnalyticSet W := analytic_inter h1 (analytic_inter h2 h3)
  have H : {p : X×X | saturatedComparator P K p.1 p.2} =
      {p : X×X | P p.1 p.2} ∪ Prod.fst '' W := by
    ext p
    constructor
    · rintro (h|⟨u,v,hu,hk,hv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(p,(u.val,v.val)),⟨hu,⟨(u,v),hk,rfl⟩,hv⟩,rfl⟩
    · rintro (h|⟨⟨q,w⟩,⟨hu,⟨⟨u,v⟩,hk,hw⟩,hv⟩,rfl⟩)
      · exact Or.inl h
      · change (u.val,v.val) = w at hw
        subst w
        exact Or.inr ⟨u,v,hu,hk,hv⟩
  rw [H]
  exact analytic_union mP.analyticSet (wA.image_of_continuous continuous_fst)

#print axioms continuousOn_denseGdelta_of_open_preimage_BP
#print axioms saturatedComparator_extension
#print axioms analytic_saturatedComparator

end InvariantsUniversality.Chapter4.MeagerSpectrum
end

section
namespace InvariantsUniversality.Chapter4.MeagerSpectrum
open Set Filter TopologicalSpace Topology MeasureTheory Function

/-- Restriction to a dense subspace preserves all ambient residual sets. -/
theorem residual_val_preimage_of_dense {X : Type*} [TopologicalSpace X] {S U : Set X}
    (dS : Dense S) (hU : U∈residual X) : (Subtype.val : S→X) ⁻¹' U∈residual S := by
  rw [mem_residual_iff] at hU
  obtain ⟨C,hC,dC,cC,hCU⟩ := hU
  apply Filter.mem_of_superset _ (preimage_mono hCU)
  rw [preimage_sInter]
  refine (countable_bInter_mem cC).mpr (fun V hV =>
    residual_of_dense_open ((hC V hV).preimage continuous_subtype_val) ?_)
  rw [dense_iff_inter_open]
  intro A oA nA
  rcases isOpen_induced_iff.mp oA with ⟨B,oB,hB⟩
  obtain ⟨x,hx⟩ := nA
  have nB : B.Nonempty := ⟨x.val, show x∈(Subtype.val : S→X) ⁻¹' B by rwa [hB]⟩
  obtain ⟨y,hy⟩ := (dC V hV).inter_open_nonempty B oB nB
  obtain ⟨z,hz⟩ := dS.inter_open_nonempty (B∩V) (oB.inter (hC V hV)) ⟨y,hy⟩
  refine ⟨⟨z,hz.2⟩,?_,hz.1.2⟩
  rw [←hB]
  exact hz.1.1

theorem baireSpace_of_residual_subtype {X : Type*} [TopologicalSpace X] [BaireSpace X]
    {S : Set X} (hS : S∈residual X) : BaireSpace S := by
  let dS := dense_of_mem_residual hS
  refine (baireSpace_iff S).mpr ?_
  intro F oF dF
  choose A oA eA using fun n => isOpen_induced_iff.mp (oF n)
  have dA (n : ℕ) : Dense (A n) := by
    rw [dense_iff_inter_open]
    intro U hU nU
    obtain ⟨x,hx⟩ := dS.inter_open_nonempty U hU nU
    obtain ⟨y,hy⟩ := (dF n).inter_open_nonempty ((Subtype.val : S→X) ⁻¹' U)
      (hU.preimage continuous_subtype_val) ⟨⟨x,hx.2⟩,hx.1⟩
    refine ⟨y.val,hy.1,show y∈(Subtype.val : S→X) ⁻¹' A n by rw [eA n]; exact hy.2⟩
  have hC : (⋂ n,A n)∩S∈residual X := inter_mem
    (countable_iInter_mem.mpr (fun n => residual_of_dense_open (oA n) (dA n))) hS
  rw [dense_iff_inter_open]
  intro U oU nU
  obtain ⟨B,oB,eB⟩ := isOpen_induced_iff.mp oU
  obtain ⟨x,hx⟩ := nU
  have nB : B.Nonempty := ⟨x.val,show x∈(Subtype.val : S→X) ⁻¹' B by rwa [eB]⟩
  obtain ⟨y,hy⟩ := (dense_of_mem_residual hC).inter_open_nonempty B oB nB
  refine ⟨⟨y,hy.2.2⟩,?_,mem_iInter.mpr ?_⟩
  · rw [←eB]
    exact hy.1
  · intro n
    rw [←eA n]
    exact mem_iInter.mp hy.2.1 n

theorem nonmeager_image_val_of_dense {X : Type*} [TopologicalSpace X]
    {S : Set X} (dS : Dense S) {A : Set S} (hA : ¬IsMeagre A) :
    ¬IsMeagre ((Subtype.val : S→X) '' A) := by
  intro hm
  apply hA
  have hh := residual_val_preimage_of_dense dS hm
  simpa only [IsMeagre,preimage_compl, Subtype.val_injective.preimage_image] using hh

/-- Ambient Baire property of the image of a Baire-property subset of a
    Baire-property carrier. This is not the generally false unrestricted
    preimage assertion for continuous maps. -/
theorem baireMeasurableSet_image_val {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : BaireMeasurableSet S) {A : Set S} (hA : BaireMeasurableSet A) :
    BaireMeasurableSet ((Subtype.val : S→X) '' A) := by
  obtain ⟨U,oU,eU⟩ := hA.residualEq_isOpen
  obtain ⟨V,oV,eV⟩ := isOpen_induced_iff.mp oU
  have hV : BaireMeasurableSet ((Subtype.val : S→X) '' U) := by
    rw [←eV,image_preimage_eq_inter_range,Subtype.range_coe]
    exact oV.baireMeasurableSet.inter hS
  apply hV.congr
  rw [eventuallyEqSet_iff]
  let D : Set S := {x | ¬ (x∈A ↔ x∈U)}
  have mD : IsMeagre D := by
    rw [IsMeagre]
    exact Filter.mem_of_superset (eventuallyEqSet_iff.mp eU)
      (fun _ hx => not_not.mpr hx)
  have hI := mD.image_val
  apply Filter.mem_of_superset hI
  intro x hx
  constructor
  · rintro ⟨y,hy,rfl⟩
    have mem : y∈A ↔ y∈U := not_not.mp (fun hn => hx ⟨y,hn,rfl⟩)
    exact ⟨y,mem.mpr hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    have mem : y∈A ↔ y∈U := not_not.mp (fun hn => hx ⟨y,hn,rfl⟩)
    exact ⟨y,mem.mp hy,rfl⟩

#print axioms residual_val_preimage_of_dense
#print axioms baireSpace_of_residual_subtype
#print axioms baireMeasurableSet_image_val

end InvariantsUniversality.Chapter4.MeagerSpectrum
end

section
universe u v w z

namespace InvariantsUniversality.Chapter4.MeagerSpectrum
open Set Filter TopologicalSpace Topology MeasureTheory Function Ordinal
open Chapter4.Interval Chapter4.FiberTests

noncomputable section

abbrev GenericTower {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a) :=
  ↥(printedGenericDiagrams (printedDiagramSpec M.schedule))

def GenericComparator {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a) :
    Chapter1.Relation (GenericTower M) := fun x y => ActualPrefix M a x.val y.val

/-- The precise range-sensitive analytic specialization of 4.1.1.
    The map must be Borel and injective on the whole raw product and
    genuinely continuous on the generic subspace, in the original topology. -/
def FullAnalyticRangeCanonization {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (ι : Type v) : Prop :=
  ∀ (K : ι → Chapter1.Relation (ActualDiagram M)),
    Chapter1.AnalyticCoarsenings (ActualPrefix M a) K →
    ∀ (V : Set (ActualDiagram M)), ¬IsMeagre V → BaireMeasurableSet V →
    ∃ (H : ActualDiagram M×(ℕ→Bool)→ActualDiagram M) (j : ι→Ordinal.{u}),
      Measurable H ∧ Injective H ∧
      ContinuousOn H ((printedGenericDiagrams (printedDiagramSpec M.schedule)) ×ˢ univ) ∧
      (∀ p,H p∈V∩printedGenericDiagrams (printedDiagramSpec M.schedule)) ∧
      (∀ i,j i≤a) ∧
      (∀ s≤a,∀ p q,ActualPrefix M s (H p) (H q) ↔ ActualPrefix M s p.1 q.1) ∧
      (∀ i p q,K i (H p) (H q) ↔ ActualPrefix M (j i) p.1 q.1)

private theorem fullPrefixAnalyticCoarsening {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) :
    Chapter1.AnalyticCoarsenings (ActualPrefix M a) (fun _ : Unit => ActualPrefix M a) := by
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (ActualDiagram M) := diagramPolish (printedDiagramSpec M.schedule)
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel hc M
  have h := prefixBorel M.L hc (printedDiagramSpec M.schedule) a
  exact ⟨fun _ => h.analyticSet, fun _ => prefixEquivalence M.L hc (printedDiagramSpec M.schedule) a,
    fun _ _ _ h => h⟩

theorem genericTower_measurableBorel {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) : BorelSpace (GenericTower M) := by
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel hc M
  exact inferInstance

theorem genericTower_standardBorel {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) : StandardBorelSpace (GenericTower M) := by
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (ActualDiagram M) := diagramPolish (printedDiagramSpec M.schedule)
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel hc M
  exact (printedGenericDiagrams_isGdelta (printedDiagramSpec M.schedule)).measurableSet.standardBorel

theorem genericTower_baire {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) : BaireSpace (GenericTower M) := by
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (ActualDiagram M) := diagramPolish (printedDiagramSpec M.schedule)
  exact baireSpace_of_residual_subtype
    (residual_of_dense_Gδ (printedGenericDiagrams_isGdelta (printedDiagramSpec M.schedule))
      (printedGenericDiagrams_dense (printedDiagramSpec M.schedule)))

theorem genericTower_selfReduce_of_fullCanonization
    {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a))
    (hCan : FullAnalyticRangeCanonization M Unit)
    (V : Set (GenericTower M)) (hV : ¬IsMeagre V) (mV : BaireMeasurableSet V) :
    ∃ g : GenericTower M→GenericTower M, Continuous g ∧ Injective g ∧ (∀ x,g x∈V) ∧
      ∀ x y,GenericComparator M x y ↔ GenericComparator M (g x) (g y) := by
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (ActualDiagram M) := diagramPolish (printedDiagramSpec M.schedule)
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel hc M
  let G := printedGenericDiagrams (printedDiagramSpec M.schedule)
  let W : Set (ActualDiagram M) := (Subtype.val : G→ActualDiagram M) '' V
  have hW : ¬IsMeagre W := nonmeager_image_val_of_dense (printedGenericDiagrams_dense _) hV
  have mW : BaireMeasurableSet W :=
    baireMeasurableSet_image_val (printedGenericDiagrams_isGdelta _).measurableSet.baireMeasurableSet mV
  obtain ⟨H,_,_,hInj,cH,hInto,_,hP,_⟩ :=
    hCan _ (fullPrefixAnalyticCoarsening M hc) W hW mW
  let t : ℕ→Bool := fun _ => false
  let g (x : GenericTower M) : GenericTower M := ⟨H (x.val,t),(hInto (x.val,t)).2⟩
  have cg : Continuous g := Continuous.subtype_mk
    (cH.comp_continuous (continuous_subtype_val.prodMk continuous_const) (fun x => ⟨x.property,trivial⟩)) _
  refine ⟨g,cg,fun x y e => Subtype.ext (congrArg Prod.fst (hInj (congrArg Subtype.val e))),?_,?_⟩
  · intro x
    obtain ⟨y,hy,he⟩ := (hInto (x.val,t)).1
    have hp : y=g x := Subtype.ext (show y.val=(g x).val from he)
    exact hp ▸ hy
  · intro x y
    exact (hP a le_rfl (x.val,t) (y.val,t)).symm

private theorem genericTower_nonempty {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) : Nonempty (GenericTower M) := by
  let _ : Countable (Rank a) := hc
  let _ : Nonempty (ActualDiagram M) := ⟨diagramDefault _⟩
  exact (printedGenericDiagrams_dense (printedDiagramSpec M.schedule)).nonempty.to_subtype

theorem genericTower_degree_of_fullCanonization
    {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a)) (ha : 0<a)
    (hCan : FullAnalyticRangeCanonization M Unit) :
    Chapter1.Reduces (FS M.L a).rel (GenericComparator M) ∧
      Chapter1.Reduces (GenericComparator M) (FS M.L a).rel := by
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (ActualDiagram M) := diagramPolish (printedDiagramSpec M.schedule)
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel hc M
  have h0 := not_isMeagre_of_isOpen (X:=ActualDiagram M) isOpen_univ
    (show (univ : Set (ActualDiagram M)).Nonempty from ⟨diagramDefault _,trivial⟩)
  obtain ⟨H,_,mH,_,_,hInto,_,hP,_⟩ :=
    hCan _ (fullPrefixAnalyticCoarsening M hc) univ h0 isOpen_univ.baireMeasurableSet
  let t : ℕ→Bool := fun _ => false
  have hF : Chapter1.Reduces (ActualPrefix M a) (GenericComparator M) :=
    ⟨fun x => ⟨H (x,t),(hInto (x,t)).2⟩,(mH.comp (measurable_id.prodMk measurable_const)).subtype_mk,
      fun x y => (hP a le_rfl (x,t) (y,t)).symm⟩
  have hB : Chapter1.Reduces (GenericComparator M) (ActualPrefix M a) :=
    ⟨Subtype.val,measurable_subtype_coe,fun _ _ => Iff.rfl⟩
  exact ⟨(fs_to_actual_prefix ha M).trans hF,hB.trans (actual_prefix_to_fs ha M)⟩

#print axioms genericTower_selfReduce_of_fullCanonization
#print axioms genericTower_degree_of_fullCanonization

/-- Positive-height second clause of the printed meager spectrum, with the
    original conditional rules on actual generic diagrams, actual same-class
    landing, and genuinely continuous injective final map. -/
theorem genericTower_forced_meager_spectrum_of_fullCanonization
    {a b : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    (N : InstantiatedPrintedIntervalTheorem b)
    (hc : Countable (Iio a)) (hbC : Countable (Iio b)) (hb : 0<b)
    {ι : Type v} {ρ : Type w} {Y : ρ→Type z} [Countable ι] [Nonempty ι]
    [∀ r,MeasurableSpace (Y r)] [∀ r,StandardBorelSpace (Y r)] [∀ r,Nonempty (Y r)]
    (hCan : FullAnalyticRangeCanonization M ι) (hSmall : FullAnalyticRangeCanonization N Unit)
    (K : ι→Chapter1.Relation (GenericTower M))
    (hEq : ∀ i,Equivalence (K i)) (hK : ∀ i,AnalyticSet {p : GenericTower M×GenericTower M | K i p.1 p.2})
    (hCoarse : ∀ i x y,GenericComparator M x y → K i x y)
    (S T : ρ→Set ι) (Q : ∀ r,Chapter1.Relation (Y r))
    (hRule : Chapter1.satisfiesKernelRules S T Q K) (U : Set ι)
    (hbD : b≤ResidualCut a M.L S T Q U)
    (V : Set (GenericTower M)) (hV : ¬IsMeagre V) (mV : BaireMeasurableSet V) :
    ∃ (x₀ : GenericTower M) (g : GenericTower N→GenericTower M),
      Continuous g ∧ Injective g ∧ (∀ x,g x∈V ∧ Chapter1.joint K U x₀ (g x)) ∧
      ∀ x y,GenericComparator N x y ↔ GenericComparator M (g x) (g y) := by
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (ActualDiagram M) := diagramPolish (printedDiagramSpec M.schedule)
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel hc M
  let G := printedGenericDiagrams (printedDiagramSpec M.schedule)
  let W : Set (ActualDiagram M) := (Subtype.val : G→ActualDiagram M) '' V
  have hW : ¬IsMeagre W := nonmeager_image_val_of_dense (printedGenericDiagrams_dense _) hV
  have mW : BaireMeasurableSet W :=
    baireMeasurableSet_image_val (printedGenericDiagrams_isGdelta _).measurableSet.baireMeasurableSet mV
  let K' (i : ι) := saturatedComparator (ActualPrefix M a) (K i)
  have hE := prefixEquivalence M.L hc (printedDiagramSpec M.schedule) a
  have hExt (i : ι) := saturatedComparator_extension hE (hEq i) (hCoarse i)
  have hK' : Chapter1.AnalyticCoarsenings (ActualPrefix M a) K' :=
    ⟨fun i => analytic_saturatedComparator (prefixBorel M.L hc (printedDiagramSpec M.schedule) a) (hK i),
      fun i => (hExt i).1,fun i => (hExt i).2.1⟩
  obtain ⟨H,j,mH,hInj,_,hInto,hj,hP,hKmp⟩ := hCan K' hK' W hW mW
  let Z (p : ActualDiagram M×(ℕ→Bool)) : GenericTower M := ⟨H p,(hInto p).2⟩
  have mz : Measurable Z := mH.subtype_mk
  have zV (p : ActualDiagram M×(ℕ→Bool)) : Z p∈V := by
    obtain ⟨y,hy,he⟩ := (hInto p).1
    have hp : y=Z p := Subtype.ext (show y.val=(Z p).val from he)
    exact hp ▸ hy
  have compare (A : Set ι) (p q : ActualDiagram M×(ℕ→Bool)) :
      Chapter1.joint K A (Z p) (Z q) ↔ ActualPrefix M (Chapter1.cut j A) p.1 q.1 := by
    rw [←Chapter1.prefix_joint (actualPrefixChain M) hj A]
    constructor
    · intro h i hi
      exact (hKmp i p q).mp (((hExt i).2.2 (Z p) (Z q)).mpr (h i hi))
    · intro h i hi
      exact ((hExt i).2.2 (Z p) (Z q)).mp ((hKmp i p q).mpr (h i hi))
  let t : ℕ→Bool := fun _ => false
  let base (x : ActualDiagram M) := Z (x,t)
  have mBase : Measurable base := mz.comp (measurable_id.prodMk measurable_const)
  have hAdm : CutAdmissible (a:=a) M.L S T Q j := by
    refine ⟨hj,fun r => ?_⟩
    obtain ⟨x,f,mf,hf⟩ := (actualClassMaximum hc M (Chapter1.cut j (S r)) (Chapter1.cut j (T r))
      (Chapter1.cut_le_height hj (T r))).attained
    let B (y : Chapter1.pointClass (ActualPrefix M (Chapter1.cut j (S r))) x) :
        Chapter1.pointClass (Chapter1.joint K (S r)) (base x) :=
      ⟨base y.val,(compare (S r) (x,t) (y.val,t)).mpr y.property⟩
    have hmap : Chapter1.Reduces
        (Chapter1.restrictRel (ActualPrefix M (Chapter1.cut j (T r)))
          (Chapter1.pointClass (ActualPrefix M (Chapter1.cut j (S r))) x))
        (Chapter1.restrictRel (Chapter1.joint K (T r))
          (Chapter1.pointClass (Chapter1.joint K (S r)) (base x))) :=
      ⟨B,(mBase.comp measurable_subtype_coe).subtype_mk,
        fun y z => (compare (T r) (y.val,t) (z.val,t)).symm⟩
    exact (show Chapter1.Reduces (IntervalCode M.L _).rel _ from ⟨f,mf,hf⟩).trans
      (hmap.trans (hRule r (base x)))
  have hbLen : b≤Chapter1.tail a (Chapter1.cut j U) :=
    hbD.trans (Chapter1.minResidual_le hAdm a U)
  have hmono : Chapter1.Reduces (FS M.L b).rel (IntervalCode M.L (Chapter1.tail a (Chapter1.cut j U))).rel := by
    have hm := intervalCodeMono M.L (countableOrdinalDown hc (Ordinal.sub_le_self _ _)) hbLen
    rw [IntervalCode,ite_eq_right hb.ne'] at hm
    exact hm
  have hL : Chapter1.Reduces (FS N.L b).rel (FS M.L b).rel := fsChangeLadders N.L M.L b hbC
  obtain ⟨r,hmax⟩ := (actualClassMaximum hc M (Chapter1.cut j U) a le_rfl).attained
  obtain ⟨F,mF,hF⟩ := (genericTower_degree_of_fullCanonization N hbC hb hSmall).2.trans
    (hL.trans (hmono.trans hmax))
  let _ : StandardBorelSpace (GenericTower N) := genericTower_standardBorel N hbC
  let _ : BorelSpace (GenericTower N) := genericTower_measurableBorel N hbC
  let _ : BorelSpace (GenericTower M) := genericTower_measurableBorel M hc
  let _ : BaireSpace (GenericTower N) := genericTower_baire N hbC
  let _ : Nonempty (GenericTower N) := genericTower_nonempty N hbC
  let _ : Countable (Rank b) := hbC
  let _ : PolishSpace (ActualDiagram N) := diagramPolish (printedDiagramSpec N.schedule)
  let _ : @MeasurableSpace.CountablySeparated (GenericTower N) inferInstance := inferInstance
  obtain ⟨code,mCode,hCode⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (GenericTower N)
  let f (x : GenericTower N) := Z ((F x).val,code x)
  have mf : Measurable f :=
    mz.comp ((measurable_subtype_coe.comp mF).prodMk mCode)
  have hinj : Injective f := fun x y h =>
    hCode (congrArg Prod.snd (hInj (congrArg Subtype.val h)))
  have hFV (x : GenericTower N) : f x∈V ∧ Chapter1.joint K U (base r) (f x) :=
    ⟨zV _, (compare U (r,t) ((F x).val,code x)).mpr (F x).property⟩
  have fh (x y : GenericTower N) :
      GenericComparator N x y ↔ GenericComparator M (f x) (f y) :=
    (hF x y).trans (hP a le_rfl ((F x).val,code x) ((F y).val,code y)).symm
  obtain ⟨C,gC,dC,cF⟩ := continuousOn_denseGdelta_of_open_preimage_BP f
    (fun A hA => (mf hA.measurableSet).baireMeasurableSet)
  obtain ⟨g,cg,gi,hg,gE⟩ := genericTower_selfReduce_of_fullCanonization N hbC hSmall C
    (not_isMeagre_of_isGδ_of_dense gC dC) gC.measurableSet.baireMeasurableSet
  exact ⟨base r,f ∘ g,cF.comp_continuous cg hg,hinj.comp gi,
    fun x => hFV (g x),fun x y => (gE x y).trans (fh (g x) (g y))⟩

#print axioms genericTower_forced_meager_spectrum_of_fullCanonization

end
end InvariantsUniversality.Chapter4.MeagerSpectrum
end

section
namespace InvariantsUniversality.Chapter4.MeagerSpectrum
open Set Filter TopologicalSpace Topology MeasureTheory Function

private theorem cantor_singleton_meagre (x : ℕ→Bool) : IsMeagre ({x} : Set (ℕ→Bool)) := by
  apply IsNowhereDense.isMeagre
  rw [IsNowhereDense,isClosed_singleton.closure_eq]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have e : y=x := mem_singleton_iff.mp (interior_subset hy)
  subst y
  obtain ⟨V,⟨q,n,rfl⟩,hx,hs⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hy isOpen_interior
  let y : ℕ→Bool := fun i => if i=n then !(x i) else x i
  have hY : y∈PiNat.cylinder q n := by
    apply PiNat.mem_cylinder_iff.mpr
    intro i hi
    exact (ite_eq_right hi.ne).trans (PiNat.mem_cylinder_iff.mp hx i hi)
  have hyx : y=x := mem_singleton_iff.mp (interior_subset (hs hY))
  have hn : Bool.not (x n)=x n := by simpa only [y,ite_eq_left rfl] using congrFun hyx n
  cases hh : x n <;> simp [hh] at hn

/-- The height-zero presentation is the actual Cantor space with equality.
    Refine the topology only to obtain the image, then return to the
    original topology using the continuous identity. -/
theorem cantor_injects_continuously_into_nonmeagerBP
    (V : Set (ℕ→Bool)) (hV : ¬IsMeagre V) (mV : BaireMeasurableSet V) :
    ∃ f : (ℕ→Bool)→(ℕ→Bool), Continuous f ∧ Injective f ∧ Set.range f⊆V := by
  let _ : PolishSpace Bool := by
    let f : Bool→ℕ := fun b => if b then 1 else 0
    have cF : Continuous f := continuous_of_discreteTopology
    have iF : Injective f := by intro i j h; cases i <;> cases j <;> simp_all [f]
    exact (cF.isClosedEmbedding iF).polishSpace
  obtain ⟨U,oU,eqU⟩ := mV.residualEq_isOpen
  obtain ⟨D,gD,dD,hD⟩ := eventually_residual.mp (eventuallyEqSet_iff.mp eqU)
  let C := U∩D
  have hCV : C⊆V := fun x hx => (hD x hx.2).mpr hx.1
  have hc : ¬IsMeagre C := by
    intro h
    apply hV
    have hm : IsMeagre Dᶜ := by
      rw [IsMeagre,compl_compl]
      exact residual_of_dense_Gδ gD dD
    apply (h.union hm).mono
    intro x hx
    by_cases hd : x∈D
    · exact Or.inl ⟨(hD x hd).mp hx,hd⟩
    · exact Or.inr hd
  have hUC : ¬C.Countable := by
    intro h
    apply hc
    have hm := isMeagre_biUnion (f:=fun x : (ℕ→Bool) => ({x} : Set (ℕ→Bool))) h
      (fun x _ => cantor_singleton_meagre x)
    exact hm.mono (fun x hx => mem_iUnion₂.mpr ⟨x,hx,mem_singleton x⟩)
  have mC : MeasurableSet C := oU.measurableSet.inter gD.measurableSet
  obtain ⟨t,ht,tPol,tC⟩ := mC.isClopenable
  obtain ⟨f,hf,cF,iF⟩ := @IsClosed.exists_nat_bool_injection_of_not_countable _ t tPol C tC.1 hUC
  have cI : @Continuous (ℕ→Bool) (ℕ→Bool) t Pi.topologicalSpace id := continuous_id_of_le ht
  exact ⟨f,@Continuous.comp _ _ _ Pi.topologicalSpace t Pi.topologicalSpace f id cI cF,
    iF,hf.trans hCV⟩

#print axioms cantor_injects_continuously_into_nonmeagerBP
end InvariantsUniversality.Chapter4.MeagerSpectrum
end

section
universe u v

namespace InvariantsUniversality.Chapter4.MeagerSpectrum
open Set Filter TopologicalSpace Topology MeasureTheory Function Ordinal
open Chapter4.Interval Chapter4.FiberTests

/-- Countable intersection of opens, with its ACTUAL induced topology, is
    Polish: graph the copies of each point in the countably many open
    subspaces and identify the resulting space as a closed subspace. -/
theorem isGdelta_polish_original {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {S : Set X} (hS : IsGδ S) : PolishSpace S := by
  obtain ⟨U,hU,eU⟩ := hS.eq_iInter_nat
  let _ (n : ℕ) : PolishSpace (U n) := (hU n).polishSpace
  let A := X×(∀ n,U n)
  let enc (x : S) : A := (x.val,fun n => ⟨x.val,mem_iInter.mp (eU ▸ x.property) n⟩)
  have hR : range enc = ⋂ n, {p : A | (p.2 n).val=p.1} := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact mem_iInter.mpr (fun _ => rfl)
    · intro h
      have he (n : ℕ) : (p.2 n).val=p.1 := mem_iInter.mp h n
      have hs : p.1 ∈ S := by
        rw [eU]
        exact mem_iInter.mpr (fun n => he n ▸ (p.2 n).property)
      exact ⟨⟨p.1,hs⟩,Prod.ext rfl (funext fun n => Subtype.ext (he n).symm)⟩
  have he : Continuous enc := continuous_subtype_val.prodMk
    (continuous_pi (fun n => Continuous.subtype_mk continuous_subtype_val _))
  have hc : IsClosed (range enc) := by
    rw [hR]
    apply isClosed_iInter
    intro n
    exact isClosed_eq (continuous_subtype_val.comp ((continuous_apply n).comp continuous_snd))
      continuous_fst
  exact (show IsClosedEmbedding enc from
    ⟨IsEmbedding.of_comp he continuous_fst IsEmbedding.subtypeVal,hc⟩).polishSpace

theorem genericTower_polish_original {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) : PolishSpace (GenericTower M) := by
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (ActualDiagram M) := diagramPolish (printedDiagramSpec M.schedule)
  exact isGdelta_polish_original (printedGenericDiagrams_isGdelta (printedDiagramSpec M.schedule))

def ContinuousInjectiveSelfCopies {X : Type*} [TopologicalSpace X]
    (E : Chapter1.Relation X) : Prop :=
  ∀ V : Set X, ¬IsMeagre V → BaireMeasurableSet V →
    ∃ f : X→X, Continuous f ∧ Injective f ∧ range f⊆V ∧
      ∀ x y,E x y ↔ E (f x) (f y)

/-- Exact first clause, positive height, in a genuinely Polish original
    presentation of the same jump degree. -/
theorem printed_positive_presentation_4_4_1_of_fullCanonization {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a)) (ha : 0<a)
    (hCan : FullAnalyticRangeCanonization M Unit) :
    PolishSpace (GenericTower M) ∧ ContinuousInjectiveSelfCopies (GenericComparator M) ∧
      Chapter1.Reduces (FS M.L a).rel (GenericComparator M) ∧
      Chapter1.Reduces (GenericComparator M) (FS M.L a).rel := by
  refine ⟨genericTower_polish_original M hc,?_,genericTower_degree_of_fullCanonization M hc ha hCan⟩
  intro V hV mV
  obtain ⟨g,cg,ig,hg,he⟩ := genericTower_selfReduce_of_fullCanonization M hc hCan V hV mV
  exact ⟨g,cg,ig,range_subset_iff.mpr hg,he⟩

/-- Exact first clause, zero height (equality on Cantor). -/
theorem printed_zero_presentation_4_4_1 :
    PolishSpace (ℕ→Bool) ∧ ContinuousInjectiveSelfCopies (@Eq (ℕ→Bool)) := by
  let _ : PolishSpace Bool := by
    let f : Bool→ℕ := fun b => if b then 1 else 0
    have cF : Continuous f := continuous_of_discreteTopology
    have iF : Injective f := by intro i j h; cases i <;> cases j <;> simp_all [f]
    exact (cF.isClosedEmbedding iF).polishSpace
  refine ⟨inferInstance,?_⟩
  intro V hV mV
  obtain ⟨f,hf,hi,hInto⟩ := cantor_injects_continuously_into_nonmeagerBP V hV mV
  exact ⟨f,hf,hi,hInto,fun _ _ => hi.eq_iff.symm⟩

/-- One range-sensitive canonization result feeds the spectrum endpoint
    and also all previously checked headline interval consumers. -/
theorem fullRange_implies_headline_canonization
    {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a))
    {ι : Type v} (h : FullAnalyticRangeCanonization M ι) : ActualAnalyticCanonization M ι := by
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace (ActualDiagram M) := diagramPolish (printedDiagramSpec M.schedule)
  have h0 := not_isMeagre_of_isOpen (X:=ActualDiagram M) isOpen_univ
    (show (univ : Set (ActualDiagram M)).Nonempty from ⟨diagramDefault _,trivial⟩)
  intro K hK
  obtain ⟨H,j,mH,_,_,_,hj,hP,hCmp⟩ := h K hK univ h0 isOpen_univ.baireMeasurableSet
  let t : ℕ→Bool := fun _ => false
  exact ⟨fun x => H (x,t),j,mH.comp (measurable_id.prodMk measurable_const),hj,
    fun x y => (hP a le_rfl (x,t) (y,t)).symm,fun i x y => hCmp i (x,t) (y,t)⟩

#print axioms fullRange_implies_headline_canonization

#print axioms genericTower_polish_original
#print axioms printed_positive_presentation_4_4_1_of_fullCanonization
#print axioms printed_zero_presentation_4_4_1

end InvariantsUniversality.Chapter4.MeagerSpectrum
end
section
universe u v w z

namespace InvariantsUniversality.Chapter4.MeagerSpectrum
open Set Filter TopologicalSpace Topology MeasureTheory Function Ordinal
open Chapter4.Interval Chapter4.FiberTests

/-- Full range, injection and continuity in the original topology are retained. -/
theorem fullAnalyticRangeCanonization_of_411
    {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) (ha : 0<a)
    {ι : Type v} [Countable ι] :
    FullAnalyticRangeCanonization M ι := by
  intro K hK V hNV hV
  obtain ⟨j,hj,_,H,mH,cH,iH,hRange,hP,hCompare⟩ :=
    actualAnalytic_411_conclusion hc ha M K hK V hV hNV
  exact ⟨H,j,mH,iH,(by
    apply cH.mono
    intro p hp
    exact hp.1),hRange,fun i=>(hj i).1,hP,hCompare⟩

theorem printed_positive_presentation_4_4_1 {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a)) (ha : 0<a) :
    PolishSpace (GenericTower M) ∧ ContinuousInjectiveSelfCopies (GenericComparator M) ∧
      Chapter1.Reduces (FS M.L a).rel (GenericComparator M) ∧
      Chapter1.Reduces (GenericComparator M) (FS M.L a).rel :=
  printed_positive_presentation_4_4_1_of_fullCanonization M hc ha
    (fullAnalyticRangeCanonization_of_411 M hc ha)

theorem printed_forced_meager_spectrum_4_4_1
    {a b : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    (N : InstantiatedPrintedIntervalTheorem b)
    (hc : Countable (Iio a)) (hbC : Countable (Iio b)) (ha : 0<a) (hb : 0<b)
    {ι : Type v} {ρ : Type w} {Y : ρ→Type z} [Countable ι] [Nonempty ι]
    [∀ r,MeasurableSpace (Y r)] [∀ r,StandardBorelSpace (Y r)] [∀ r,Nonempty (Y r)]
    (K : ι→Chapter1.Relation (GenericTower M))
    (hEq : ∀ i,Equivalence (K i)) (hK : ∀ i,AnalyticSet {p : GenericTower M×GenericTower M | K i p.1 p.2})
    (hCoarse : ∀ i x y,GenericComparator M x y → K i x y)
    (S T : ρ→Set ι) (Q : ∀ r,Chapter1.Relation (Y r))
    (hRule : Chapter1.satisfiesKernelRules S T Q K) (U : Set ι)
    (hbD : b≤ResidualCut a M.L S T Q U)
    (V : Set (GenericTower M)) (hV : ¬IsMeagre V) (mV : BaireMeasurableSet V) :
    ∃ (x₀ : GenericTower M) (g : GenericTower N→GenericTower M),
      Continuous g ∧ Injective g ∧ (∀ x,g x∈V ∧ Chapter1.joint K U x₀ (g x)) ∧
      ∀ x y,GenericComparator N x y ↔ GenericComparator M (g x) (g y) :=
  genericTower_forced_meager_spectrum_of_fullCanonization M N hc hbC hb
    (fullAnalyticRangeCanonization_of_411 M hc ha)
    (fullAnalyticRangeCanonization_of_411 N hbC hb)
    K hEq hK hCoarse S T Q hRule U hbD V hV mV

end InvariantsUniversality.Chapter4.MeagerSpectrum

#print axioms InvariantsUniversality.Chapter4.MeagerSpectrum.fullAnalyticRangeCanonization_of_411
#print axioms InvariantsUniversality.Chapter4.MeagerSpectrum.printed_positive_presentation_4_4_1
#print axioms InvariantsUniversality.Chapter4.MeagerSpectrum.printed_zero_presentation_4_4_1
#print axioms InvariantsUniversality.Chapter4.MeagerSpectrum.printed_forced_meager_spectrum_4_4_1
end
