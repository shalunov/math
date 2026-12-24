import IUPrintedForestGenericCutStock
import IUAnalyticBairePullback
import IUCategoryNamedStabilizerDescentStock

universe u v w t
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology TopologicalSpace
open scoped Classical
noncomputable section

namespace PrintedForestDiagramSpec
variable {M : Type v} (F : PrintedForestDiagramSpec.{u,v} M)

def Supports (S : Set M) (E : F.Space→F.Space→Prop) : Prop :=
  ∀ ⦃x y⦄,(∀ m∈S,Interval.Prefix (F.diagram m) (F.height m) (x m) (y m))→E x y

def zeroOff (S : Set M) (j : F.Cut) : F.Cut :=
  fun m=>if m∈S then j m else 0

theorem zeroOff_le (S : Set M) {j : F.Cut} (h : j≤F.height) : F.zeroOff S j≤F.height := by
  intro m
  by_cases hm : m∈S <;> simp [zeroOff,hm,h m]

theorem genericCut_zeroOff [Countable M] {S : Set M} {E : F.Space→F.Space→Prop}
    (hE : Equivalence E) (hS : F.Supports S E) {j : F.Cut} (hj : F.GenericCut E j) :
    F.GenericCut E (F.zeroOff S j) := by
  let _ (m : M) : Countable (Rank (F.height m)) := F.count m
  let _ (m : M) : PolishSpace (Diagram (F.diagram m)) := diagramPolish _
  let _ : PolishSpace F.Space := F.space_polish
  let _ : Countable S := inferInstance
  let _ : Countable (Sᶜ : Set M) := inferInstance
  let A := selectedPayloads (fun m=>Diagram (F.diagram m)) S
  let B := remainingPayloads (fun m=>Diagram (F.diagram m)) S
  let _ : PolishSpace A := inferInstanceAs (PolishSpace (∀ m : S,Diagram (F.diagram m.val)))
  let _ : PolishSpace B := inferInstanceAs (PolishSpace (∀ m : (Sᶜ : Set M),Diagram (F.diagram m.val)))
  let _ : Nonempty B := ⟨fun m r=>distinctEntry ((F.diagram m.val).shape r)⟩
  let H : F.Space≃ₜ A×B := payloadSplit (fun m=>Diagram (F.diagram m)) S
  obtain ⟨C,hC,hImply⟩ := hj
  have hc : H.symm ⁻¹' C∈residual (A×B) :=
    (tendsto_residual_of_isOpenMap H.symm.continuous H.symm.isOpenMap).eventually hC
  have hParam := eventually_comeager_sections hc
  let G := {x : F.Space | {t : B | H.symm ((H x).1,t)∈C}∈residual B}
  have hA : IsOpenMap (fun x : F.Space=>(H x).1) := isOpenMap_fst.comp H.isOpenMap
  have hAC : Continuous (fun x : F.Space=>(H x).1) := H.continuous.fst
  have hG : G∈residual F.Space := (tendsto_residual_of_isOpenMap hAC hA).eventually hParam
  refine ⟨G,hG,?_⟩
  intro x hx y hy hxy
  have hx' : ∀ᶠ t : B in residual _,H.symm ((H x).1,t)∈C := hx
  have hy' : ∀ᶠ t : B in residual _,H.symm ((H y).1,t)∈C := hy
  obtain ⟨t,htx,hty⟩ := (dense_of_mem_residual (hx'.and hy')).nonempty
  let push (p : F.Space) := H.symm ((H p).1,t)
  have hs (p : F.Space) (m : M) (hm : m∈S) : push p m=p m :=
    congrFun (congrArg Prod.fst (H.apply_symm_apply ((H p).1,t))) ⟨m,hm⟩
  have ht (p : F.Space) (m : M) (hm : m∉S) : push p m=t ⟨m,hm⟩ :=
    congrFun (congrArg Prod.snd (H.apply_symm_apply ((H p).1,t))) ⟨m,hm⟩
  have hLeft : E x (push x) := hS fun m hm=>by
    rw [hs x m hm]
    exact (prefixEquivalence (F.ladder m) (F.count m) (F.diagram m) (F.height m)).refl _
  have hRight : E y (push y) := hS fun m hm=>by
    rw [hs y m hm]
    exact (prefixEquivalence (F.ladder m) (F.count m) (F.diagram m) (F.height m)).refl _
  have hSame : F.Prefix j (push x) (push y) := by
    intro m
    by_cases h : m∈S
    · rw [hs x m h,hs y m h]
      have hp := hxy m
      simpa only [zeroOff,ite_eq_left h] using hp
    · rw [ht x m h,ht y m h]
      exact (prefixEquivalence (F.ladder m) (F.count m) (F.diagram m) (j m)).refl _
  exact hE.trans hLeft (hE.trans (hImply _ htx _ hty hSame) (hE.symm hRight))

theorem leastGenericCut_for_finite_support [Countable M] (E : F.Space→F.Space→Prop)
    (hE : Equivalence E) (S : Finset M) (hS : F.Supports (↑S : Set M) E) :
    ∃ j : F.Cut,j≤F.height ∧ F.GenericCut E j ∧ (∀ m∉S,j m=0) ∧
      ∀ k : F.Cut,k≤F.height → F.GenericCut E k → j≤k := by
  let L : Set F.Cut :=
    {j | j≤F.height ∧ F.GenericCut E j ∧ ∀ m∉S,j m=0}
  have hExt : ∀ {x y},F.Prefix F.height x y→E x y := fun h=>hS fun m _=>h m
  have hNorm (j : F.Cut) (hj : j≤F.height) (hcut : F.GenericCut E j) :
      F.zeroOff (↑S : Set M) j∈L :=
    ⟨F.zeroOff_le _ hj,F.genericCut_zeroOff hE hS hcut,fun m hm=>ite_eq_right hm⟩
  have hFull : F.GenericCut E F.height :=
    ⟨univ,univ_mem,fun _ _ _ _=>hExt⟩
  have lNE : L.Nonempty := ⟨F.zeroOff (↑S : Set M) F.height,hNorm _ le_rfl hFull⟩
  have Lmeet {j k : F.Cut} (hj : j∈L) (hk : k∈L) : F.cutMeet j k∈L :=
    ⟨fun m=>(min_le_left _ _).trans (hj.1 m),F.genericCut_closed_meet E hE hExt hj.2.1 hk.2.1,
      fun m hm=>by simp [cutMeet,hj.2.2 m hm,hk.2.2 m hm]⟩
  have hMin (m : M) : ∃ c∈L,∀ q∈L,c m≤q m := by
    let V : Set Ordinal.{u} := (fun j : F.Cut=>j m) '' L
    obtain ⟨a,ha,hBest⟩ := (wellFounded_lt (α:=Ordinal.{u})).has_min V (lNE.image _)
    obtain ⟨c,hc,rfl⟩ := ha
    exact ⟨c,hc,fun q hq=>le_of_not_gt (hBest (q m) ⟨q,hq,rfl⟩)⟩
  have hf (R : Finset M) : ∃ j∈L, ∀ m∈R,∀ k∈L,j m≤k m := by
    induction R using Finset.induction_on with
    | empty =>
      obtain ⟨j,hj⟩ := lNE
      exact ⟨j,hj,by simp⟩
    | insert m A hm ih =>
      obtain ⟨j,hj,hJ⟩ := ih
      obtain ⟨c,hc,hC⟩ := hMin m
      refine ⟨F.cutMeet j c,Lmeet hj hc,?_⟩
      intro w hw q hq
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact (min_le_right _ _).trans (hC q hq)
      · exact (min_le_left _ _).trans (hJ w hw q hq)
  obtain ⟨j,hj,hjmin⟩ := hf S
  refine ⟨j,hj.1,hj.2.1,hj.2.2,?_⟩
  intro k hk hkc m
  by_cases hm : m∈S
  · simpa [zeroOff,hm] using hjmin m hm (F.zeroOff (↑S : Set M) k) (hNorm k hk hkc)
  · rw [hj.2.2 m hm]
    exact zero_le

end PrintedForestDiagramSpec

#print axioms PrintedForestDiagramSpec.genericCut_zeroOff
#print axioms PrintedForestDiagramSpec.leastGenericCut_for_finite_support

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical
noncomputable section

/-- A sectionwise zero-one event is looked up on a real open set of parameters,
after just one residual restriction. This does not select a witness in each fibre. -/
theorem parametric_residual_section_open_decision {Z : Type v} {P : Type w}
    [TopologicalSpace Z] [PolishSpace Z] [TopologicalSpace P] [PolishSpace P] [Nonempty P]
    {A : Set (Z×P)} (hA : BaireMeasurableSet A)
    (dichotomy : ∀ z, {p : P | (z,p)∈A}∈residual P ∨ {p : P | (z,p)∉A}∈residual P) :
    ∃ O : Set Z, IsOpen O ∧ ∃ W : Set Z,W∈residual Z ∧
      ∀ z∈W,({p : P | (z,p)∈A}∈residual P ↔ z∈O) := by
  obtain ⟨U,oU,hEq⟩ := hA.residualEq_isOpen
  have hSections := eventually_comeager_sections hEq.mem_iff
  let O := Prod.fst '' U
  refine ⟨O, isOpenMap_fst _ oU,_,hSections,?_⟩
  intro z hz
  let S : Set P := {p | (z,p)∈A}
  let V : Set P := {p | (z,p)∈U}
  have oV : IsOpen V := oU.preimage (continuous_const.prodMk continuous_id)
  have he : ∀ᵇ p : P,p∈S ↔ p∈V := hz
  have hO : z∈O ↔ V.Nonempty := by
    constructor
    · rintro ⟨⟨a,b⟩,h,rfl⟩
      exact ⟨b,h⟩
    · rintro ⟨p,hp⟩
      exact ⟨(z,p),hp,rfl⟩
  rw [hO]
  constructor
  · intro hr
    have hnV : ∀ᵇ p : P,p∈V :=
      (he.and (show ∀ᵇ p : P,p∈S from hr)).mono fun _ h=>h.1.mp h.2
    exact (dense_of_mem_residual hnV).nonempty
  · intro hn
    rcases dichotomy z with hp|hnp
    · exact hp
    · exfalso
      have hZ : ∀ᵇ p : P,p∉V :=
        (he.and (show ∀ᵇ p : P,p∉S from hnp)).mono fun _ h hp=>h.2 (h.1.mpr hp)
      obtain ⟨p,hp,hp'⟩ := (dense_of_mem_residual hZ).inter_open_nonempty V oV hn
      exact hp' hp

namespace PrintedForestDiagramSpec
variable {M : Type v} (F : PrintedForestDiagramSpec.{u,v} M)

abbrev IndependentMoves := ∀ m : M,RawReindexing (F.diagram m)

def independentAction (k : F.Cut) (f : F.IndependentMoves) : F.Independent k ≃ₜ F.Independent k :=
  Homeomorph.piCongrRight fun m=>IndependentPairData.reindex (f m) (k m)

theorem independentAction_transitive (k : F.Cut)
    (U V : Set (F.Independent k)) (oU : IsOpen U) (oV : IsOpen V)
    (hU : U.Nonempty) (hV : V.Nonempty) :
    ∃ R : F.IndependentMoves,∃ p∈U,F.independentAction k R p∈V := by
  obtain ⟨x,hx⟩ := hU
  obtain ⟨y,hy⟩ := hV
  obtain ⟨A,W,hW,hWA⟩ := isOpen_pi_iff.mp oU x hx
  obtain ⟨B,T,hT,hTB⟩ := isOpen_pi_iff.mp oV y hy
  let W' (m : M) := if m∈A then W m else univ
  let T' (m : M) := if m∈B then T m else univ
  have op (m : M) : IsOpen (W' m) ∧ IsOpen (T' m) := by
    constructor
    · by_cases hm : m∈A
      · simpa [W',hm] using (hW m hm).1
      · simp [W',hm]
    · by_cases hm : m∈B
      · simpa [T',hm] using (hT m hm).1
      · simp [T',hm]
  have ne (m : M) : (W' m).Nonempty ∧ (T' m).Nonempty := by
    constructor
    · refine ⟨x m,?_⟩
      by_cases hm : m∈A
      · simpa [W',hm] using (hW m hm).2
      · simp [W',hm]
    · refine ⟨y m,?_⟩
      by_cases hm : m∈B
      · simpa [T',hm] using (hT m hm).2
      · simp [T',hm]
  have opt (m : M) : ∃ R : RawReindexing (F.diagram m),
      ∃ p∈W' m, IndependentPairData.reindex R (k m) p∈T' m :=
    IndependentPairData.topologicallyTransitive (F.count m)
      (F.schedule m) (k m) (W' m) (T' m) (op m).1 (op m).2 (ne m).1 (ne m).2
  choose R p hp hRp using opt
  refine ⟨R,p,hWA (fun m hm=>?_ ),hTB (fun m hm=>?_ )⟩
  · have hm' : m∈A := hm
    have hh : p m∈W' m := hp m
    simpa only [W',ite_eq_left hm'] using hh
  · have hm' : m∈B := hm
    have hh : (F.independentAction k R p) m∈T' m := hRp m
    simpa only [T',ite_eq_left hm'] using hh

theorem independentAction_left (k : F.Cut) (R : F.IndependentMoves) (p : F.Independent k) :
    F.Prefix F.height (F.left k p) (F.left k (F.independentAction k R p)) := by
  intro m
  change Interval.Prefix (F.diagram m) (F.height m) (p m).left
    (IndependentPairData.reindex (R m) (k m) (p m)).left
  rw [IndependentPairData.reindex_left]
  exact (R m).prefixRelated _ _

theorem independentAction_right (k : F.Cut) (R : F.IndependentMoves) (p : F.Independent k) :
    F.Prefix F.height (F.right k p) (F.right k (F.independentAction k R p)) := by
  intro m
  change Interval.Prefix (F.diagram m) (F.height m) (p m).right
    (IndependentPairData.reindex (R m) (k m) (p m)).right
  rw [IndependentPairData.reindex_right]
  exact (R m).prefixRelated _ _

theorem independent_agreement_dichotomy [Countable M] (k : F.Cut)
    (E : F.Space→F.Space→Prop) (hE : Equivalence E)
    (hExt : ∀ {x y},F.Prefix F.height x y→E x y)
    (hB : BaireMeasurableSet {p : F.Independent k | E (F.left k p) (F.right k p)}) :
    {p : F.Independent k | E (F.left k p) (F.right k p)}∈residual _ ∨
      {p : F.Independent k | ¬E (F.left k p) (F.right k p)}∈residual _ := by
  let _ : PolishSpace (F.Independent k) := F.independent_polish k
  apply residualDichotomy_of_transitive _ hB (range (F.independentAction k))
  · rintro _ ⟨R,rfl⟩ p
    have eL := hExt (F.independentAction_left k R p)
    have eR := hExt (F.independentAction_right k R p)
    exact ⟨fun e=>hE.trans eL (hE.trans e (hE.symm eR)),
      fun e=>hE.trans (hE.symm eL) (hE.trans e eR)⟩
  · intro U V hoU hoV hnU hnV
    obtain ⟨R,p,hp,hRp⟩ := F.independentAction_transitive k U V hoU hoV hnU hnV
    exact ⟨_,mem_range_self R,p,hp,hRp⟩

theorem independent_nonempty (k : F.Cut) : Nonempty (F.Independent k) :=
  ⟨fun m=>(fun r=>distinctEntry ((F.diagram m).shape r.1),fun r=>distinctEntry ((F.diagram m).shape r.1),
    fun r=>distinctEntry ((F.diagram m).shape r.1))⟩

theorem parametric_genericCut_decision [Countable M]
    {Z : Type w} [TopologicalSpace Z] [PolishSpace Z] (k : F.Cut)
    (E : Z→F.Space→F.Space→Prop) (hE : ∀ z,Equivalence (E z))
    (hExt : ∀ z {x y},F.Prefix F.height x y→E z x y)
    (hAna : AnalyticSet {p : Z×F.Space×F.Space | E p.1 p.2.1 p.2.2}) :
    ∃ O : Set Z,IsOpen O ∧ ∃ W : Set Z,W∈residual Z ∧
      ∀ z∈W,(F.GenericCut (E z) k ↔ z∈O) := by
  let _ : PolishSpace F.Space := F.space_polish
  let _ : PolishSpace (F.Independent k) := F.independent_polish k
  let _ : Nonempty (F.Independent k) := F.independent_nonempty k
  let A := {p : Z×F.Independent k | E p.1 (F.left k p.2) (F.right k p.2)}
  have hA : BaireMeasurableSet A :=
    AnalyticBaire.analytic_baire (hAna.preimage
      (continuous_fst.prodMk (((F.left_openQuotientMap k).continuous.comp continuous_snd).prodMk
        ((F.right_openQuotientMap k).continuous.comp continuous_snd))))
  have hd (z : Z) : {p : F.Independent k | (z,p)∈A}∈residual _ ∨
      {p : F.Independent k | (z,p)∉A}∈residual _ :=
    F.independent_agreement_dichotomy k (E z) (hE z) (hExt z)
      (AnalyticBaire.analytic_baire (hAna.preimage
        (continuous_const.prodMk ((F.left_openQuotientMap k).continuous.prodMk
          (F.right_openQuotientMap k).continuous))))
  obtain ⟨O,oO,W,hW,h⟩ := parametric_residual_section_open_decision hA hd
  exact ⟨O,oO,W,hW,fun z hz=>(F.independentAgreement_iff_genericCut k (E z) (hE z) (hExt z)).symm.trans (h z hz)⟩

end PrintedForestDiagramSpec

#print axioms parametric_residual_section_open_decision
#print axioms PrintedForestDiagramSpec.independent_agreement_dichotomy
#print axioms PrintedForestDiagramSpec.parametric_genericCut_decision

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical
noncomputable section

theorem countable_Iic_of_rank {a : Ordinal.{u}} (hc : Countable (Rank a)) :
    Countable (Iic a) := by
  let _ : Countable (Rank a) := hc
  let f (j : Iic a) : Option (Rank a) := if h : j.val<a then some ⟨j.val,h⟩ else none
  refine Function.Injective.countable (f:=f) ?_
  intro j k e
  by_cases hj : j.val<a <;> by_cases hk : k.val<a
  · have he : some (⟨j.val,hj⟩ : Rank a)=some (⟨k.val,hk⟩ : Rank a) := by
      simpa only [f,dite_eq_left hj,dite_eq_left hk] using e
    have hh : (⟨j.val,hj⟩ : Rank a)=⟨k.val,hk⟩ := Option.some.inj he
    exact Subtype.ext (congrArg (fun q : Rank a=>q.val) hh)
  · simp [f,hj,hk] at e
  · simp [f,hj,hk] at e
  · exact Subtype.ext ((le_antisymm j.property (le_of_not_gt hj)).trans
      (le_antisymm k.property (le_of_not_gt hk)).symm)

namespace PrintedForestDiagramSpec
variable {M : Type v} (F : PrintedForestDiagramSpec.{u,v} M)

def SupportedCut (S : Finset M) :=
  {j : F.Cut // j≤F.height ∧ ∀ m∉S,j m=0}

theorem supportedCut_countable (S : Finset M) : Countable (F.SupportedCut S) := by
  let _ (m : ↑S) : Countable (Iic (F.height m.val)) := countable_Iic_of_rank (F.count m.val)
  let f (j : F.SupportedCut S) (m : ↑S) : Iic (F.height m.val) :=
    ⟨j.val m.val,j.property.1 m.val⟩
  refine Function.Injective.countable (f:=f) fun j k he=>Subtype.ext (funext fun m=>?_ )
  by_cases hm : m∈S
  · exact congrArg Subtype.val (congrFun he ⟨m,hm⟩)
  · exact (j.property.2 m hm).trans (k.property.2 m hm).symm

theorem exists_parameter_continuous_least_cut_bank [Countable M]
    {Z : Type w} [TopologicalSpace Z] [PolishSpace Z] {I : Type t} [Countable I]
    (support : I→Finset M) (K : I→Z→F.Space→F.Space→Prop)
    (hE : ∀ i z,Equivalence (K i z)) (hS : ∀ i z,F.Supports (↑(support i) : Set M) (K i z))
    (hAna : ∀ i,AnalyticSet {p : Z×F.Space×F.Space | K i p.1 p.2.1 p.2.2}) :
    ∃ B : Set Z,IsGδ B ∧ Dense B ∧
      ∃ j : ∀ i : I,Z→F.SupportedCut (support i),
        (∀ i z,F.GenericCut (K i z) (j i z).val ∧
          ∀ k : F.Cut,k≤F.height → F.GenericCut (K i z) k→(j i z).val≤k) ∧
        ∀ i,∀ z∈B,∃ V : Set Z,IsOpen V ∧ z∈V ∧ ∀ z'∈B∩V,j i z'=j i z := by
  let Vect := fun i : I=>F.SupportedCut (support i)
  let _ (i : I) : Countable (Vect i) := F.supportedCut_countable (support i)
  let J := Σ i : I,Vect i
  have hOpt (i : I) (z : Z) := F.leastGenericCut_for_finite_support (K i z) (hE i z) (support i) (hS i z)
  let j (i : I) (z : Z) : Vect i :=
    ⟨(hOpt i z).choose,(hOpt i z).choose_spec.1,(hOpt i z).choose_spec.2.2.1⟩
  have hJ (i : I) (z : Z) : F.GenericCut (K i z) (j i z).val ∧
      ∀ k : F.Cut,k≤F.height → F.GenericCut (K i z) k → (j i z).val≤k :=
    ⟨(hOpt i z).choose_spec.2.1,(hOpt i z).choose_spec.2.2.2⟩
  have hExt (i : I) (z : Z) {x y : F.Space} (h : F.Prefix F.height x y) : K i z x y :=
    hS i z (fun m _=>h m)
  choose O hO W hW hEval using fun p : J=>
    F.parametric_genericCut_decision p.2.val (K p.1) (hE p.1) (hExt p.1) (hAna p.1)
  let C (p : J) : Set Z :=
    O p ∩ ⋂ (q : Vect p.1), if p.2.val≤q.val then univ else (O ⟨p.1,q⟩)ᶜ
  have mC (p : J) : BaireMeasurableSet (C p) := by
    let _ : MeasurableSpace Z := borel Z
    let _ : BorelSpace Z := ⟨rfl⟩
    apply ((hO p).measurableSet.inter ?_).baireMeasurableSet
    apply MeasurableSet.iInter
    intro q
    split
    · exact MeasurableSet.univ
    · exact (hO _).measurableSet.compl
  have hEquiv (z : Z) (hz : ∀ p,z∈W p) (p : J) :
      j p.1 z=p.2 ↔ z∈C p := by
    rcases p with ⟨i,a⟩
    constructor
    · intro he
      have h1 : z∈O ⟨i,a⟩ := (hEval ⟨i,a⟩ z (hz _)).mp (he ▸ (hJ i z).1)
      refine ⟨h1,mem_iInter.mpr fun q=>?_ ⟩
      by_cases h : a.val≤q.val
      · simpa only [ite_eq_left h] using (mem_univ z)
      · rw [ite_eq_right h]
        intro hQ
        have hh := (hEval ⟨i,q⟩ z (hz _)).mpr hQ
        have hle := (hJ i z).2 _ q.property.1 hh
        change j i z=a at he
        rw [he] at hle
        exact h hle
    · intro hc
      have hA : F.GenericCut (K i z) a.val := (hEval ⟨i,a⟩ z (hz _)).mpr hc.1
      have h1 := (hJ i z).2 _ a.property.1 hA
      have h2 : a.val≤(j i z).val := by
        by_contra h
        have hh := mem_iInter.mp hc.2 (j i z)
        rw [ite_eq_right h] at hh
        exact hh ((hEval ⟨i,j i z⟩ z (hz _)).mp (hJ i z).1)
      exact Subtype.ext (le_antisymm h1 h2)
  choose V hV eV using fun p : J=>(mC p).residualEq_isOpen
  have hAll : ∀ᵇ z : Z, (∀ p,z∈W p) ∧ (∀ p,z∈C p ↔ z∈V p) :=
    (eventually_countable_forall.mpr hW).and
      (eventually_countable_forall.mpr fun p=>(eV p).mem_iff)
  obtain ⟨B,dB,hB,bB⟩ := mem_residual.mp hAll
  refine ⟨B,hB,bB,j,hJ,?_⟩
  intro i z hz
  let p : J := ⟨i,j i z⟩
  have hb := dB hz
  refine ⟨V p,hV p,(hb.2 p).mp ((hEquiv z hb.1 p).mp rfl),?_⟩
  intro z' hz'
  have hb' := dB hz'.1
  exact (hEquiv z' hb'.1 p).mpr ((hb'.2 p).mpr hz'.2)

end PrintedForestDiagramSpec

#print axioms PrintedForestDiagramSpec.exists_parameter_continuous_least_cut_bank

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical
noncomputable section

namespace PrintedForestDiagramSpec
variable {M : Type v} [Countable M] (F : PrintedForestDiagramSpec.{u,v} M)

/-- The genuine joint single-diagram implication. A separate choice of
a comeager set in each parameter section is not used. -/
theorem joint_individual_domain_at_fixed_cut {Z : Type w} [TopologicalSpace Z] [PolishSpace Z]
    (k : F.Cut) (E : Z→F.Space→F.Space→Prop) (hE : ∀ z,Equivalence (E z))
    (hExt : ∀ z {x y},F.Prefix F.height x y→E z x y)
    (hAna : AnalyticSet {p : Z×F.Space×F.Space | E p.1 p.2.1 p.2.2})
    (hCut : ∀ z,F.GenericCut (E z) k) :
    ∃ G : Set (Z×F.Space),IsGδ G ∧ Dense G ∧
      (∀ q∈G,q.2∈F.genericSpace) ∧
      ∀ z x y, (z,x)∈G → (z,y)∈G → F.Prefix k x y → E z x y := by
  let _ : PolishSpace F.Space := F.space_polish
  let _ : PolishSpace (F.Independent k) := F.independent_polish k
  let _ : PolishSpace (F.Suffix k) := F.suffix_polish k
  let _ : Nonempty (F.Suffix k) := F.suffix_nonempty k
  let A := {q : Z×F.Independent k | E q.1 (F.left k q.2) (F.right k q.2)}
  have hA : BaireMeasurableSet A :=
    AnalyticBaire.analytic_baire (hAna.preimage
      (continuous_fst.prodMk (((F.left_openQuotientMap k).continuous.comp continuous_snd).prodMk
        ((F.right_openQuotientMap k).continuous.comp continuous_snd))))
  have hJoint : A∈residual _ :=
    CategoryNames.comeager_of_comeager_sections hA (Eventually.of_forall fun z=>
      (F.independentAgreement_iff_genericCut k (E z) (hE z) (hExt z)).mpr (hCut z))
  let H : (Z×F.Space)×F.Suffix k ≃ₜ Z×F.Independent k :=
    (Homeomorph.prodAssoc Z F.Space (F.Suffix k)).trans
      ((Homeomorph.refl Z).prodCongr (F.independentSplit k))
  have hT : ∀ᵇ q : (Z×F.Space)×F.Suffix k,E q.1.1 q.1.2 (F.appendTail k q.1.2 q.2) := by
    have h := (tendsto_residual_of_isOpenMap H.continuous H.isOpenMap).eventually hJoint
    exact h.mono fun q hq=>by
      change E q.1.1 (F.left k (F.independentSplit k (q.1.2,q.2)))
        (F.right k (F.independentSplit k (q.1.2,q.2))) at hq
      simpa only [independentSplit_left,independentSplit_right] using hq
  have hSec := eventually_comeager_sections hT
  have hReg : ∀ᵇ q : Z×F.Space,q.2∈F.genericSpace :=
    (tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd).eventually F.genericSpace_residual
  obtain ⟨G,hG,gdG,denG⟩ := mem_residual.mp (hReg.and hSec)
  refine ⟨G,gdG,denG,fun q hq=>(hG hq).1,?_⟩
  intro z x y hx hy hxy
  have px := hG hx
  have py := hG hy
  obtain ⟨H,hH⟩ : ∃ H : ∀ m, RawTail (F.diagram m) (k m) (x m) ≃ₜ
      RawTail (F.diagram m) (k m) (y m),
      ∀ m t, Interval.Prefix (F.diagram m) (F.height m) t.1 ((H m) t).1 := by
    choose e hp _ using fun m => printedInjectivePrefixTailHomeomorphism (F.count m)
      (F.schedule m) (x m) (y m)
      (printedGenericDiagrams_injective _ _ (px.1 m))
      (printedGenericDiagrams_injective _ _ (py.1 m)) (hxy m)
    exact ⟨e,hp⟩
  let U (m : M) := ((rawTailSuffix (F.diagram m) (k m) (x m)).symm.trans (H m)).trans
    (rawTailSuffix (F.diagram m) (k m) (y m))
  let G' : F.Suffix k ≃ₜ F.Suffix k := Homeomorph.piCongrRight U
  have hP : ∀ᵇ s : F.Suffix k,E z y (F.appendTail k y (G' s)) :=
    (tendsto_residual_of_isOpenMap G'.continuous G'.isOpenMap).eventually py.2
  have hxS : ∀ᵇ s : F.Suffix k,E z x (F.appendTail k x s) := px.2
  obtain ⟨s,hs,hs'⟩ := (dense_of_mem_residual (hxS.and hP)).nonempty
  refine (hE z).trans hs ((hE z).trans (hExt z (fun m=>?_)) ((hE z).symm hs'))
  have he :
      (F.appendTail k y (G' s)) m =
        ((H m) ((rawTailSuffix (F.diagram m) (k m) (x m)).symm (s m))).1 := by
    simp [appendTail,G',U]
  rw [he]
  exact hH m _

end PrintedForestDiagramSpec

#print axioms PrintedForestDiagramSpec.joint_individual_domain_at_fixed_cut

end
end InvariantsUniversality.Chapter4.Interval
