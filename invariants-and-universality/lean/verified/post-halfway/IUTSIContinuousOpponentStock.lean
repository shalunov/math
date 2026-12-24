import IUTSIInvariantReadToEPiStock
import IUOrbitMonotoneReaderStock

namespace InvariantsUniversality.NonarchimedeanTSI
open Set Function Filter Topology TopologicalSpace MeasureTheory
open MarkedFreeze (BorelRed)
open MarkedFreeze.ExhaustionRoster (IsPi03)
open BorelCategory (sourceOrbit monotone_orbit_read_of_reduction)
open HKLColoring (graphOf)
open JPCube (Cantor)
open EPiToken (epi)
open scoped Classical Topology
noncomputable section
universe u v w h z

def skipTag {Z : Type z} (D : Setoid Z) : Setoid (Bool×Z) where
  r a b := a.1=b.1 ∧ (a.1=true→D a.2 b.2)
  iseqv := ⟨fun _p=>⟨rfl,fun _=>D.refl _⟩,
    fun {_x _y} e=>⟨e.1.symm,fun hy=>D.symm (e.2 (e.1.trans hy))⟩,
    fun {_x _y _w} e₁ e₂=>⟨e₁.1.trans e₂.1,fun hx=>D.trans (e₁.2 hx) (e₂.2 (e₁.1.symm.trans hx))⟩⟩

theorem skipTag_pi03 {Z : Type z} [TopologicalSpace Z] (D : Setoid Z)
    (hD : ∀ z,IsPi03 {w | D z w}) (x : Bool×Z) : IsPi03 {w | skipTag D x w} := by
  have hc : IsClosed {w : Bool×Z | w.1=x.1} := isClosed_eq continuous_fst continuous_const
  by_cases e : x.1=true
  · obtain ⟨F,hF,he⟩ := hD x.2
    refine ⟨fun i j=>{w : Bool×Z | w.1=x.1}∩Prod.snd ⁻¹' F i j,
      fun i j=>hc.inter ((hF i j).preimage continuous_snd),?_⟩
    ext p
    change (x.1=p.1 ∧ (x.1=true→D x.2 p.2)) ↔ _
    have ep : D x.2 p.2 ↔ p.2∈⋂ i,⋃ j,F i j := by
      rw [←he]
      rfl
    rw [ep]
    simp only [e,forall_const,mem_iInter,mem_iUnion,mem_inter_iff,mem_ofPred_eq,mem_preimage]
    constructor
    · rintro ⟨h,hh⟩ i
      obtain ⟨j,hj⟩ := hh i
      exact ⟨j,h.symm,hj⟩
    · intro h
      obtain ⟨_,h₀,_⟩ := h 0
      exact ⟨h₀.symm,fun i=>let ⟨j,_,hj⟩:=h i; ⟨j,hj⟩⟩
  · refine ⟨fun _ _=>{w : Bool×Z | w.1=x.1},fun _ _=>hc,?_⟩
    ext p
    change (x.1=p.1 ∧ (x.1=true→D x.2 p.2)) ↔ _
    simp only [e,Bool.false_eq_true,false_implies,and_true,mem_iInter,mem_iUnion,mem_ofPred_eq,exists_const,forall_const]
    exact eq_comm

theorem sourceOrbit_graph_analytic {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    {X : Type v} [TopologicalSpace X] [PolishSpace X] [MulAction G X] [ContinuousSMul G X] :
    AnalyticSet (graphOf (sourceOrbit G : Setoid X)) := by
  rw [show graphOf (sourceOrbit G : Setoid X) = range (fun p : G×X=>(p.2,p.1 • p.2)) by
    ext p
    constructor
    · rintro ⟨g,h⟩
      exact ⟨(g,p.1),Prod.ext rfl h⟩
    · rintro ⟨⟨g,x⟩,rfl⟩
      exact ⟨g,rfl⟩]
  exact analyticSet_range_of_polishSpace (continuous_snd.prodMk (continuous_fst.smul continuous_snd))

theorem pi03_source_orbit_reducing_to_quotient_chart_reduces_epi
    {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (B : QuotientChartBasis.{u,w} G) [∀ n,Countable (B.K n)]
    {X : Type v} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X]
    {H : Type h} [Group H] [TopologicalSpace H] [PolishSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    {Z : Type z} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [MulAction H Z] [Nonempty Z]
    (mact : Measurable (fun p : H×Z=>p.1 • p.2))
    (hZ : MeasurableSet (graphOf (sourceOrbit H : Setoid Z)))
    (hPi : ∀ z,IsPi03 {w : Z | sourceOrbit H z w})
    (hF : BorelRed (sourceOrbit H : Setoid Z) (sourceOrbit G : Setoid X)) :
    BorelRed (sourceOrbit H : Setoid Z) (epi (B:=Cantor)) := by
  obtain ⟨f,mf,hf⟩ := hF
  let C := sourceOrbit H (Z:=Z)
  let E := sourceOrbit G (Z:=X)
  obtain ⟨A,r,mA,mr,hInv,hIn,hMono⟩ :=
    monotone_orbit_read_of_reduction (G:=H) (E:=E) sourceOrbit_graph_analytic hZ mact mf
      (fun z w=>(hf z w).symm)
  let t : X→Bool×Z := fun x=>(if x∈A then true else false,r x)
  have mt : Measurable t := (measurable_const.ite mA measurable_const).prodMk mr
  have hti (x : X) (g : G) : skipTag C (t x) (t (g • x)) := by
    have he : E x (g • x) := ⟨g,rfl⟩
    have hh := hInv x (g • x) he
    change (t x).1=(t (g • x)).1 ∧ ((t x).1=true→C (t x).2 (t (g • x)).2)
    dsimp only [t]
    by_cases h : x∈A
    · rw [ite_eq_left h,ite_eq_left (hh.mp h)]
      exact ⟨rfl,fun _=>hMono x h (g • x) (hh.mp h) he⟩
    · rw [ite_eq_right h,ite_eq_right (fun hh'=>h (hh.mpr hh'))]
      exact ⟨rfl,fun e=>Bool.noConfusion e⟩
  apply invariant_pi03_borel_read_to_epi B (skipTag C) (skipTag_pi03 C hPi) t mt hti C f mf
    (fun z w h=>(hf z w).mp h)
  intro z w h
  have hh : C (r (f z)) (r (f w)) := h.2 (ite_eq_left (hIn z).1)
  exact C.trans (C.symm (hIn z).2) (C.trans hh (hIn w).2)

end
end InvariantsUniversality.NonarchimedeanTSI

#print axioms InvariantsUniversality.NonarchimedeanTSI.pi03_source_orbit_reducing_to_quotient_chart_reduces_epi
