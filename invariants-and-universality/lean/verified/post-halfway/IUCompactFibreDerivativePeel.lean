import IUCompactFibreOpenHits

open Set Function Filter MeasureTheory Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.CountableNovikov
open PrimeExtension PrimeChain

universe u v

/-- Fibrewise closure of an analytic graph, in the fixed compact output. -/
def fibreClosureGraph {X : Type u} (P : Set (X×Cantor)) : Set (X×Cantor) :=
  {p | p.2∈closure (fibreSection P p.1)}

theorem fibreClosureGraph_analytic {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {P : Set (X×Cantor)} (aP : AnalyticSet P) : AnalyticSet (fibreClosureGraph P) := by
  have eq : fibreClosureGraph P = ⋂ n,prefixHull P n :=
    Set.ext (fun p=>(prefixHull_iff_closure P p.1 p.2).symm.trans mem_iInter.symm)
  rw [eq]
  exact AnalyticSet.iInter (prefixHull_analytic aP)

def badFibreOn {X : Type u} {W : Type v} (f : W→X×Cantor)
    (Q : Set (X×Cantor)) (Z V : Set W) : Set W :=
  (Prod.fst∘f) ⁻¹' (Prod.fst '' ((fibreClosureGraph (f '' (Z∩V)))∩Q))

def fibreDerivative {X : Type u} {W : Type v} (f : W→X×Cantor)
    (Q : Set (X×Cantor)) (V : ℕ→Set W) (Z : Set W) : Set W :=
  Z∩⋂ n,(V n)ᶜ∪badFibreOn f Q Z (V n)

theorem badFibreOn_analytic {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {W : Type v} [TopologicalSpace W] [PolishSpace W]
    {f : W→X×Cantor} (cf : Continuous f) {Q : Set (X×Cantor)} (aQ : AnalyticSet Q)
    {Z V : Set W} (aZ : AnalyticSet Z) (aV : AnalyticSet V) :
    AnalyticSet (badFibreOn f Q Z V) := by
  have h : AnalyticSet ((fibreClosureGraph (f '' (Z∩V)))∩Q) :=
    analytic_binary_inter
      (fibreClosureGraph_analytic ((analytic_binary_inter aZ aV).image_of_continuous cf)) aQ
  exact (h.image_of_continuous continuous_fst).preimage (continuous_fst.comp cf)

theorem fibreDerivative_analytic {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {W : Type v} [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W]
    {f : W→X×Cantor} (cf : Continuous f) {Q : Set (X×Cantor)} (aQ : AnalyticSet Q)
    {V : ℕ→Set W} (oV : ∀ n,IsOpen (V n)) {Z : Set W} (aZ : AnalyticSet Z) :
    AnalyticSet (fibreDerivative f Q V Z) := by
  apply analytic_binary_inter aZ
  apply AnalyticSet.iInter
  intro n
  have H (k : Bool) : AnalyticSet (if k then (V n)ᶜ else badFibreOn f Q Z (V n)) := by
    cases k
    · exact badFibreOn_analytic cf aQ aZ (oV n).measurableSet.analyticSet
    · exact (oV n).isClosed_compl.analyticSet
  have E : (⋃ k : Bool,if k then (V n)ᶜ else badFibreOn f Q Z (V n)) =
      (V n)ᶜ ∪ badFibreOn f Q Z (V n) := by
    ext x
    simp only [mem_iUnion,mem_union,Bool.exists_bool,Bool.false_eq_true,ite_false,ite_true]
    exact or_comm
  rw [← E]
  exact AnalyticSet.iUnion H

theorem fibreDerivative_peel {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {W : Type v} [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W]
    {f : W→X×Cantor} (cf : Continuous f) {Q : Set (X×Cantor)} (aQ : AnalyticSet Q)
    {V : ℕ→Set W} (oV : ∀ n,IsOpen (V n)) {Z B : Set W}
    (aZ : AnalyticSet Z) (mB : MeasurableSet B) (cover : fibreDerivative f Q V Z⊆B) :
    ∃ D : ℕ→ClopenLayerField X,f '' (Z\B)⊆⋃ n,(D n).graph ∧ ∀ n,Disjoint Q (D n).graph := by
  let R (n : ℕ) := (Z\B)∩((V n)ᶜ∪badFibreOn f Q Z (V n))
  have aZB : AnalyticSet (Z\B) := analytic_binary_inter aZ mB.compl.analyticSet
  have aR (n : ℕ) : AnalyticSet (R n) := by
    let C (k : Bool) := if k then (V n)ᶜ else badFibreOn f Q Z (V n)
    have ac (k : Bool) : AnalyticSet (C k) := by
      cases k
      · exact badFibreOn_analytic cf aQ aZ (oV n).measurableSet.analyticSet
      · exact (oV n).isClosed_compl.analyticSet
    have eq : (⋃ k,C k) = (V n)ᶜ∪badFibreOn f Q Z (V n) := by
      ext x
      simp only [C,mem_iUnion,mem_union,Bool.exists_bool,Bool.false_eq_true,ite_false,ite_true]
      exact or_comm
    exact analytic_binary_inter aZB (eq ▸ AnalyticSet.iUnion ac)
  have noR : (⋂ n,R n)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hin := mem_iInter.mp hw 0
    exact hin.1.2 (cover ⟨hin.1.1,mem_iInter.mpr (fun n=>(mem_iInter.mp hw n).2)⟩)
  obtain ⟨U,mU,iU,noU⟩ := countable_analytic_novikov R aR noR
  let S (n : ℕ) := (Z\B)\U n
  have good (n : ℕ) {w : W} (hw : w∈S n) : w∈Z∩V n ∧ w∉badFibreOn f Q Z (V n) := by
    have hbad : w∉(V n)ᶜ ∪ badFibreOn f Q Z (V n) := fun h=>hw.2 (iU n ⟨hw.1,h⟩)
    exact ⟨⟨hw.1.1,not_not.mp (fun hn=>hbad (Or.inl hn))⟩,fun h=>hbad (Or.inr h)⟩
  have avoid (n : ℕ) (x : X) :
      Disjoint (closure (fibreSection (f '' S n) x)) (fibreSection Q x) := by
    rw [Set.disjoint_left]
    intro y hy hq
    obtain ⟨y',_,hy'⟩ := mem_closure_iff.mp hy Set.univ isOpen_univ (mem_univ y)
    obtain ⟨w,hw,eq⟩ := hy'
    have inc : fibreSection (f '' S n) x ⊆ fibreSection (f '' (Z∩V n)) x := by
      rintro z ⟨t,ht,e⟩
      exact ⟨t,(good n ht).1,e⟩
    have obs : (x,y)∈fibreClosureGraph (f '' (Z∩V n))∩Q :=
      ⟨closure_mono inc hy,hq⟩
    have eqX : (f w).1=x := congrArg Prod.fst eq
    exact (good n hw).2 ⟨(x,y),obs,eqX.symm⟩
  have build (n : ℕ) : ∃ D : ClopenLayerField X,(f '' S n)⊆D.graph ∧ Disjoint Q D.graph :=
    compact_fibre_separation
      ((analytic_binary_inter aZB (mU n).compl.analyticSet).image_of_continuous cf) aQ (avoid n)
  choose D inc dis using build
  refine ⟨D,?_,dis⟩
  rintro _ ⟨w,hw,rfl⟩
  have out : w∉⋂ n,U n := by rw [noU]; exact notMem_empty _
  obtain ⟨n,hn⟩ : ∃ n,w∉U n := by simpa only [mem_iInter,not_forall] using out
  exact mem_iUnion.mpr ⟨n,inc n ⟨w,⟨hw,hn⟩,rfl⟩⟩

end InvariantsUniversality.CountableNovikov
