import IUPrintedForestDisagreementAndSupportFusedStock
import IUCategoryNamedStabilizerDescentStock
universe u v w
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 3900000

theorem locally_constant_clopen_pred {Z : Type w} [TopologicalSpace Z] {A : Type v} (j : Z→A)
    (h : ∀ z,∃ V : Set Z,IsOpen V ∧ z∈V ∧ ∀ z'∈V,j z'=j z) (P : A→Prop) :
    IsClopen {z | P (j z)} := by
  have op (P : A→Prop) : IsOpen {z | P (j z)} := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨V,hV,hzV,hj⟩ := h z
    exact Filter.mem_of_superset (hV.mem_nhds hzV) (fun z' hz'=>by
      change P (j z')
      rw [hj z' hz']
      exact hz)
  exact ⟨isOpen_compl_iff.mp (op (fun a=>¬P a)),op P⟩

namespace PrintedForestDiagramSpec
variable {M : Type v} [Countable M] (F : PrintedForestDiagramSpec.{u,v} M)
variable {Z : Type w} [TopologicalSpace Z] [PolishSpace Z]

/-- Positive single tests at a varying least cut, using its actual
clopen level sets, not separate unmatched choices in each section. -/
theorem parameter_positive_family
    (S : Finset M) (K : Z→F.Space→F.Space→Prop)
    (hE : ∀ z,Equivalence (K z)) (hExt : ∀ z {x y},F.Prefix F.height x y→K z x y)
    (hAna : AnalyticSet {p : Z×F.Space×F.Space | K p.1 p.2.1 p.2.2})
    (j : Z→F.SupportedCut S) (hj : ∀ z,F.GenericCut (K z) (j z).val)
    (hConst : ∀ z,∃ V : Set Z,IsOpen V ∧ z∈V ∧ ∀ q∈V,j q=j z) :
    ∃ G : Set (Z×F.Space), IsGδ G ∧ Dense G ∧
      ∀ z x y,(z,x)∈G → (z,y)∈G → F.Prefix (j z).val x y→K z x y := by
  let _ : PolishSpace F.Space := F.space_polish
  let _ : Countable (F.SupportedCut S) := F.supportedCut_countable S
  have perCut (k : F.SupportedCut S) : ∃ G : Set (Z×F.Space),IsGδ G ∧ Dense G ∧
      ∀ z x y,(z,x)∈G → (z,y)∈G → j z=k → F.Prefix k.val x y → K z x y := by
    let L (z : Z) (x y : F.Space) := j z=k → K z x y
    have he (z : Z) : Equivalence (L z) :=
      ⟨fun x _=>(hE z).refl x,fun e h=>(hE z).symm (e h),fun e f h=>(hE z).trans (e h) (f h)⟩
    have hg (z : Z) : F.GenericCut (L z) k.val := by
      by_cases eq : j z=k
      · obtain ⟨G,hG,hk⟩ := eq ▸ hj z
        exact ⟨G,hG,fun x hx y hy hh _=>hk x hx y hy hh⟩
      · exact ⟨univ,univ_mem,fun _ _ _ _ _ e=>False.elim (eq e)⟩
    let C : Set (Z×F.Space×F.Space) := {p | j p.1=k}
    have hC : IsClopen C := (locally_constant_clopen_pred j hConst (·=k)).preimage continuous_fst
    have ha : AnalyticSet {p : Z×F.Space×F.Space | L p.1 p.2.1 p.2.2} := by
      have eq : {p : Z×F.Space×F.Space | L p.1 p.2.1 p.2.2} =
          Cᶜ ∪ (C ∩ {p | K p.1 p.2.1 p.2.2}) := by
        ext p
        simp only [L,C,mem_ofPred_eq,mem_union,mem_compl_iff,mem_inter_iff]
        by_cases h : j p.1=k <;> simp [h]
      rw [eq]
      let R := {p : Z×F.Space×F.Space | K p.1 p.2.1 p.2.2}
      let arr : Bool→Set (Z×F.Space×F.Space)
        | false=>C
        | true=>R
      have ei : C∩R=⋂ b,arr b := by
        ext x
        constructor
        · intro h
          exact mem_iInter.mpr (fun b=>match b with | false=>h.1 | true=>h.2)
        · intro h
          exact ⟨mem_iInter.mp h false,mem_iInter.mp h true⟩
      have hi : AnalyticSet (C∩R) := by
        rw [ei]
        exact AnalyticSet.iInter fun b=>match b with
          | false=>hC.1.analyticSet
          | true=>hAna
      let join : Bool→Set (Z×F.Space×F.Space)
        | false=>Cᶜ
        | true=>C∩R
      have eu : Cᶜ∪(C∩R)=⋃ b,join b := by
        ext x
        constructor
        · rintro (h|h)
          · exact mem_iUnion.mpr ⟨false,h⟩
          · exact mem_iUnion.mpr ⟨true,h⟩
        · intro h
          obtain ⟨b,hb⟩ := mem_iUnion.mp h
          cases b with
          | false=>exact Or.inl hb
          | true=>exact Or.inr hb
      change AnalyticSet (Cᶜ ∪ (C∩R))
      rw [eu]
      exact AnalyticSet.iUnion fun b=>match b with
        | false=>hC.2.isClosed_compl.analyticSet
        | true=>hi
    obtain ⟨G,hG,hDense,_,hP⟩ := F.joint_individual_domain_at_fixed_cut k.val L he
      (fun z _ _ h _=>hExt z h) ha hg
    exact ⟨G,hG,hDense,fun z x y hx hy e h=>hP z x y hx hy h e⟩
  choose G hG hd hP using perCut
  exact ⟨⋂ k,G k,IsGδ.iInter hG,dense_iInter_of_Gδ hG hd,fun z x y hx hy h=>
    hP (j z) z x y (mem_iInter.mp hx _) (mem_iInter.mp hy _) rfl h⟩

end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.parameter_positive_family

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Filter Topology TopologicalSpace MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 5400000
namespace PrintedForestDiagramSpec
variable {M : Type v} [Countable M] {F : PrintedForestDiagramSpec.{u,v} M}
variable {Z : Type w} [TopologicalSpace Z] [PolishSpace Z]

def supportIndex (S : Finset M) : ↥S↪M := ⟨Subtype.val,Subtype.val_injective⟩

namespace CorpusCoding
variable (C : F.CorpusCoding)

def Realized (S : Finset M) (p : ∀ i : ↥S,F.ViewType i.1) : Prop :=
  ∃ x y : F.Space,∀ i : ↥S,C.Fits i.1 x y (p i)

def BadPanel (S : Finset M) (p : ∀ i : ↥S,F.ViewType i.1) (j : F.SupportedCut S) : Prop :=
  C.Realized S p ∧ ∃ i : ↥S,F.viewCut (p i)<j.1 i.1

theorem parameter_negative_family
    (S : Finset M) (K : Z→F.Space→F.Space→Prop) (hE : ∀ z,Equivalence (K z))
    (hS : ∀ z,F.Supports (↑S : Set M) (K z))
    (hAna : AnalyticSet {p : Z×F.Space×F.Space | K p.1 p.2.1 p.2.2})
    (gap : ∀ m,PrintedWidthTwo (L:=F.ladder m) (F.height m))
    (j : Z→F.SupportedCut S)
    (hMin : ∀ z k,k≤F.height → F.GenericCut (K z) k → (j z).val≤k)
    (hConst : ∀ z,∃ V : Set Z,IsOpen V ∧ z∈V ∧ ∀ q∈V,j q=j z)
    (p : ∀ i : ↥S,F.ViewType i.1) :
    ∃ O : ℕ→Set (Z×(F.viewProduct (supportIndex S) p).Space),
      (∀ n,IsOpen (O n) ∧ Dense (O n)) ∧
      ∀ z d,(∀ n,(z,d)∈O n) → C.BadPanel S p (j z) →
        ¬F.supportedRelation S (K z)
          (fun i=>F.viewProductRead (supportIndex S) p d i false)
          (fun i=>F.viewProductRead (supportIndex S) p d i true) := by
  let I := ↥S
  let idx : I↪M := supportIndex S
  let A := F.subfamily idx
  let E (z : Z) (x y : A.Space) := F.supportedRelation S (K z) x y
  let X := (F.viewProduct idx p).Space
  let _ : PolishSpace F.Space := F.space_polish
  let _ : PolishSpace ((F.subfamily (Subtype.val : ↥S→M)).Space) :=
    (F.subfamily (Subtype.val : ↥S→M)).space_polish
  let _ : PolishSpace A.Space := A.space_polish
  have ha : AnalyticSet {p : Z×A.Space×A.Space | E p.1 p.2.1 p.2.2} := by
    exact hAna.preimage
      (continuous_fst.prodMk (((F.extendFrom_continuous S).comp (continuous_fst.comp continuous_snd)).prodMk
        ((F.extendFrom_continuous S).comp (continuous_snd.comp continuous_snd))))
  have he (z : Z) : Equivalence (E z) :=
    ⟨fun _=>(hE z).refl _,fun h=>(hE z).symm h,fun h h'=>(hE z).trans h h'⟩
  have ext (z : Z) {x y : A.Space} (h : A.Prefix A.height x y) : E z x y :=
    F.supportedRelation_extends S (K z) (hS z) h
  let agree : Set (Z×X) := {q | E q.1 (fun i=>F.viewProductRead idx p q.2 i false)
      (fun i=>F.viewProductRead idx p q.2 i true)}
  let active : Set Z := {z | C.BadPanel S p (j z)}
  let good : Set (Z×X) := (Prod.fst ⁻¹' active)ᶜ ∪ agreeᶜ
  have jointBP : BaireMeasurableSet agree :=
    AnalyticBaire.analytic_baire (ha.preimage
      (continuous_fst.prodMk
        ((continuous_pi fun i=>(F.viewProductRead_continuous idx p i false).comp continuous_snd).prodMk
          (continuous_pi fun i=>(F.viewProductRead_continuous idx p i true).comp continuous_snd))))
  have actClopen : IsClopen active := locally_constant_clopen_pred j hConst _
  have actBP : BaireMeasurableSet (Prod.fst ⁻¹' active : Set (Z×X)) := by
    let _ : MeasurableSpace (Z×X) := borel _
    let _ : BorelSpace (Z×X) := ⟨rfl⟩
    exact (actClopen.2.preimage continuous_fst).measurableSet.baireMeasurableSet
  have pointwise (z : Z) : {d : X | (z,d)∈good}∈residual X := by
    by_cases hz : z∈active
    · obtain ⟨⟨x,y,hp⟩,m,hm⟩ := hz
      have hh : ∃ k P,p m=some (k,P) ∧ k.1<(j z).1 m.1 := by
        cases eq : p m with
        | none =>
          have hn : F.height m.1<(j z).1 m.1 := by simpa only [eq,viewCut] using hm
          exact False.elim (((j z).2.1 m.1).not_gt hn)
        | some q =>
          obtain ⟨k,P⟩ := q
          exact ⟨k,P,rfl,by simpa only [eq,viewCut] using hm⟩
      obtain ⟨k,P,hp',hLt⟩ := hh
      have fail : ¬A.GenericCut (E z) (A.criticalCut m k.1) := by
        intro hc
        let full := F.criticalCut m.1 k.1
        have eq : A.criticalCut m k.1=(fun i : I=>full i.1) := by
          funext i
          by_cases e : i=m
          · subst i
            exact (show A.criticalCut m k.1 m=k.1 from ite_eq_left rfl).trans
              (show full m.1=k.1 from ite_eq_left rfl).symm
          · have en : i.1≠m.1 := fun h=>e (Subtype.ext h)
            exact (show A.criticalCut m k.1 i=A.height i from ite_eq_right e).trans
              (show full i.1=F.height i.1 from ite_eq_right en).symm
        have hF : F.GenericCut (K z) full := F.supportedRelation_genericCut_lift S (K z) (hE z) (hS z) full (eq ▸ hc)
        have bound : full≤F.height := by
          intro i
          by_cases e : i=m.1
          · subst i
            exact (show full m.1=k.1 from ite_eq_left rfl).symm ▸ k.2.le
          · exact le_of_eq (ite_eq_right e)
        have hh := hMin z full bound hF m.1
        exact hLt.not_ge (hh.trans_eq (show full m.1=k.1 from ite_eq_left rfl))
      have hAnaZ : AnalyticSet {p : A.Space×A.Space | E z p.1 p.2} :=
        ha.preimage (continuous_const.prodMk continuous_id)
      have neg := C.finite_realized_view_disagreement idx gap x y p hp m k P hp'
        (E z) (he z) (ext z) hAnaZ fail
      exact Filter.Eventually.mono neg (fun _ h=>Or.inr h)
    · exact Eventually.of_forall (fun _=>Or.inl hz)
  have all : good∈residual _ :=
    CategoryNames.comeager_of_comeager_sections (actBP.compl.union jointBP.compl) (Eventually.of_forall pointwise)
  obtain ⟨O,hO,hD,hMem⟩ := residual_contains_denseOpen_tests all
  refine ⟨O,fun n=>⟨hO n,hD n⟩,?_⟩
  intro z d h hd
  rcases hMem (z,d) h with hn|hn
  · exact False.elim (hn hd)
  · exact hn

end CorpusCoding
end PrintedForestDiagramSpec
end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.PrintedForestDiagramSpec.CorpusCoding.parameter_negative_family
