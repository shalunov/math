import IUCategoryNamedStabilizerForwardStock
import IUIndependentPairTests
import Mathlib.Topology.Algebra.Group.Basic

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open InvariantsUniversality.Chapter4.Interval
open scoped Classical Topology
noncomputable section

def homeomorphPullRegularOpen {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    (h : W ≃ₜ X) : RegularOpen X ≃o RegularOpen W where
  toFun U := ⟨h ⁻¹' U.val,by rw [←h.preimage_closure,←h.preimage_interior,U.2]⟩
  invFun U := ⟨h.symm ⁻¹' U.val,by rw [←h.symm.preimage_closure,←h.symm.preimage_interior,U.2]⟩
  left_inv U := by apply Subtype.ext;ext x;simp
  right_inv U := by apply Subtype.ext;ext x;simp
  map_rel_iff' := by
    intro U V
    exact ⟨fun e x hx=>by
      have hh := e (show h (h.symm x)∈U.val by simpa using hx)
      change h (h.symm x)∈V.val at hh
      simpa using hh,preimage_mono⟩

theorem homeomorph_category_reader {X W : Type*}
    [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace W] [BaireSpace W] [MeasurableSpace W] [BorelSpace W] (h : W ≃ₜ X)
    (A : Set X) (mA : MeasurableSet A) :
    homeomorphPullRegularOpen h (categoryTruth A mA.baireMeasurableSet) =
      categoryTruth (h ⁻¹' A) ((h.continuous.measurable mA).baireMeasurableSet) := by
  have hh := tendsto_residual_of_isOpenMap h.continuous h.isOpenMap
  apply (RegularOpen.eq_iff_residualEq _ _).mpr
  apply EventuallyEq.trans ?_ (categoryTruth_reads _ _).symm
  apply Filter.eventuallyEqSet_iff.mpr
  exact hh.eventually (Filter.eventuallyEqSet_iff.mp (categoryTruth_reads _ _))

/-- Converse Kuratowski–Ulam for Baire predicates, paired with the
checked forward section theorem from the actual prefix library. -/
theorem comeager_of_comeager_sections {X W : Type*}
    [TopologicalSpace X] [BaireSpace X] [TopologicalSpace W] [BaireSpace W]
    [SecondCountableTopology W] [BaireSpace (X×W)]
    {A : Set (X×W)} (hA : BaireMeasurableSet A)
    (hSec : ∀ᵇ x : X, ∀ᵇ w : W, (x,w)∈A) : A∈residual (X×W) := by
  obtain ⟨O,ho,he⟩ := hA.residualEq_isOpen
  have hh := Filter.eventuallyEqSet_iff.mp he
  have hPair := eventually_comeager_sections hh
  have hO : Dense O := by
    apply dense_iff_inter_open.mpr
    intro V hv hn
    obtain ⟨⟨x,w⟩,hx⟩ := hn
    obtain ⟨U,T,hU,hT,hxU,hwT,hsub⟩ := isOpen_prod_iff.mp hv x w hx
    obtain ⟨a,ha,hGood⟩ := (dense_of_mem_residual (hSec.and hPair)).inter_open_nonempty U hU ⟨x,hxU⟩
    obtain ⟨b,hb,hB⟩ := (dense_of_mem_residual (hGood.1.and hGood.2)).inter_open_nonempty T hT ⟨w,hwT⟩
    exact ⟨(a,b),hsub ⟨ha,hb⟩,hB.2.mp hB.1⟩
  filter_upwards [residual_of_dense_open ho hO,hh] with x hx hx'
  exact hx'.mpr hx

#print axioms homeomorph_category_reader
#print axioms comeager_of_comeager_sections
end
end InvariantsUniversality.Chapter4.CategoryNames

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open InvariantsUniversality.Chapter4.AnalyticBaire
open InvariantsUniversality.Chapter4.Interval
open scoped Classical Topology
noncomputable section

private def differenceAtFixedSecond {X S : Type*}
    [TopologicalSpace X] [TopologicalSpace S] [Group S] [IsTopologicalGroup S] :
    S×(X×S) ≃ₜ S×(X×S) where
  toFun p := (p.2.2⁻¹*p.1,p.2)
  invFun q := (q.2.2*q.1,q.2)
  left_inv p := by rcases p with ⟨t,x,v⟩; simp
  right_inv p := by rcases p with ⟨t,x,v⟩; simp
  continuous_toFun :=
    ((continuous_snd.snd.inv).mul continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_snd.snd.mul continuous_fst).prodMk continuous_snd

/-- On a full point-name stabilizer, the spare-coordinate translations
already force a representative depending only on the first coordinate.
This uses the actual Polish category, not independent ground names. -/
theorem stabilize_projection_descends
    {X S Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [Group S] [IsTopologicalGroup S]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Nonempty X] [Nonempty Y]
    {jX : X→ℕ→Bool} (hX : MeasurableEmbedding jX)
    {jY : Y→ℕ→Bool} (hY : MeasurableEmbedding jY)
    (F : X→X→Prop) (hF : ∀ x,F x x)
    (R : Y→Y→Prop) (hR : AnalyticSet {p : Y×Y | R p.1 p.2})
    (r : NicePointName (X:=X×S) jY)
    (hStab :
      let x : NicePointName (X:=X×S) jX := toNicePoint hX Prod.fst measurable_fst
      ∀ e : RegularOpen (X×S)≃o RegularOpen (X×S),
        namedRelated hY R (substitutePoint e hY r) r ↔
          namedRelated hX F (substitutePoint e hX x) x) :
    ∃ f : X→Y, Measurable f ∧ ∀ᵇ p : X×S, R (f p.1) (readNicePoint hY r p) := by
  let k := readNicePoint hY r
  have mk : Measurable k := readNicePoint_measurable hY r
  let x : NicePointName (X:=X×S) jX := toNicePoint hX Prod.fst measurable_fst
  have hx : readNicePoint hX x =ᵇ (Prod.fst : X×S→X) := read_toNicePoint hX _ _
  have hEvery (t : S) : ∀ᵇ p : X×S, R (k (p.1,p.2*t)) (k p) := by
    let J : X×S ≃ₜ X×S := (Homeomorph.refl X).prodCongr (Homeomorph.mulRight t)
    let e := homeomorphPullRegularOpen J
    have hcat := tendsto_residual_of_isOpenMap J.continuous J.isOpenMap
    have he (A : Set (X×S)) (mA : MeasurableSet A) := homeomorph_category_reader J A mA
    have hMoved : readNicePoint hX (substitutePoint e hX x) =ᵇ
          (Prod.fst : X×S→X) ∘ J :=
      substitute_toNicePoint_read e J.continuous.measurable hcat he hX Prod.fst measurable_fst
    have hInput : namedRelated hX F (substitutePoint e hX x) x := by
      apply (namedRelated_iff_of_residualEq hX hMoved hx).mpr
      exact Eventually.of_forall fun p => hF p.1
    have hOutput := (hStab e).mpr hInput
    have hOutMoved : readNicePoint hY (substitutePoint e hY r) =ᵇ k ∘ J :=
      read_substitutePoint_eq_comp_reader e J.continuous.measurable he hY r
    exact (namedRelated_iff_of_residualEq hY hOutMoved EventuallyEq.rfl).mp hOutput
  let A : Set (S×(X×S)) := {q | R (k (q.2.1,q.2.2*q.1)) (k q.2)}
  have hA : AnalyticSet A :=
    Chapter1.analytic_preimage_measurable hR
      ((mk.comp (measurable_snd.fst.prodMk (measurable_snd.snd.mul measurable_fst))).prodMk
        (mk.comp measurable_snd))
  have hAr : A∈residual _ := comeager_of_comeager_sections (analytic_baire hA)
    (Eventually.of_forall hEvery)
  let T := differenceAtFixedSecond (X:=X) (S:=S)
  have hK : ∀ᵇ q : S×(X×S),R (k (q.2.1,q.1)) (k q.2) := by
    have hT := tendsto_residual_of_isOpenMap T.continuous T.isOpenMap
    apply (hT.eventually hAr).mono
    intro q h
    change R (k (q.2.1,q.2.2*(q.2.2⁻¹*q.1))) (k q.2) at h
    simpa only [mul_inv_cancel_left] using h
  obtain ⟨w,hw⟩ := (dense_of_mem_residual (eventually_comeager_sections hK)).nonempty
  exact ⟨fun a=>k (a,w),mk.comp (measurable_id.prodMk measurable_const),hw⟩

#print axioms stabilize_projection_descends
end
end InvariantsUniversality.Chapter4.CategoryNames
