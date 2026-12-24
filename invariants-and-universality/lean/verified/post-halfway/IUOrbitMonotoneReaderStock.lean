import IUPositiveRelationSelectorStock
import IUMarkedOrbitAnalyticReaderStock
import AnalyticHull

namespace InvariantsUniversality.BorelCategory
open Set Function Filter Topology TopologicalSpace MeasureTheory
open HKLColoring (graphOf analytic_inter)
open MarkedFreeze.PolishOrbitObstruction (analytic_preimage_measurable)
open scoped Classical Topology
noncomputable section
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable {X : Type v} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Z : Type w} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction G Z] [Nonempty Z]

def sourceOrbit (G : Type u) [Group G] {Z : Type w} [MulAction G Z] : Setoid Z where
  r y z := ∃ g : G,g • y=z
  iseqv := ⟨fun y=>⟨1,one_smul G y⟩,fun {y z} ⟨g,h⟩=>⟨g⁻¹,by rw [←h,inv_smul_smul]⟩,
    fun {x y z} ⟨g,h⟩ ⟨k,j⟩=>⟨k*g,by rw [mul_smul,h,j]⟩⟩

theorem monotone_orbit_read_of_reduction {E : Setoid X}
    (hE : AnalyticSet (graphOf E))
    (hZ : MeasurableSet (graphOf (sourceOrbit G : Setoid Z)))
    (mact : Measurable (fun p : G×Z=>p.1 • p.2))
    {f : Z→X} (hf : Measurable f)
    (hred : ∀ z w,E (f z) (f w) ↔ sourceOrbit G z w) :
    ∃ (B : Set X) (r : X→Z), MeasurableSet B ∧ Measurable r ∧
      (∀ x y,E x y→(x∈B ↔ y∈B)) ∧ (∀ z,f z∈B ∧ sourceOrbit G (r (f z)) z) ∧
      ∀ x∈B,∀ y∈B,E x y→sourceOrbit G (r x) (r y) := by
  let M := sourceOrbit G (Z:=Z)
  let P₀ : Set (X×Z) := {p | E p.1 (f p.2)}
  let J : Set ((X×Z)×(X×Z)) := {p | E p.1.1 p.2.1 ∧ ¬M p.1.2 p.2.2}
  have p₀ : AnalyticSet P₀ :=
    analytic_preimage_measurable hE (measurable_fst.prodMk (hf.comp measurable_snd))
  have j₀ : AnalyticSet J := analytic_inter
    (analytic_preimage_measurable hE (measurable_fst.fst.prodMk measurable_snd.fst))
    ((hZ.compl.preimage (measurable_fst.snd.prodMk measurable_snd.snd)).analyticSet)
  have hInd : HKLColoring.RelIndependent J P₀ := by
    intro p hp q hq hpq
    exact hpq.2 ((hred _ _).mp (E.trans (E.symm hp) (E.trans hpq.1 hq)))
  have symmJ : ∀ p q,(p,q)∈J→(q,p)∈J := by
    intro p q h
    exact ⟨E.symm h.1,fun e=>h.2 (M.symm e)⟩
  obtain ⟨P,hsub,hP,hNo⟩ := HKLColoring.exists_measurable_independent_hull
    (MeasurableSet.univ.analyticSet : AnalyticSet (univ : Set (X×Z))) p₀ j₀ symmJ hInd
  have hSame (x y : X) (z w : Z) (hz : (x,z)∈P) (hw : (y,w)∈P)
      (h : E x y) : M z w := by
    by_contra e
    exact hNo _ hz _ hw ⟨h,e⟩
  obtain ⟨r,mr,hr⟩ := posRelation_closed_metric_uniformization hP mact
    (fun x y z hy hz=>hSame x x y z hy hz (E.refl x))
  let A : Set X := Prod.fst '' P₀
  let U : Set X := (fun x=>(x,r x)) ⁻¹' positiveRelation (G:=G) P
  have hU : MeasurableSet U :=
    (positiveRelation_borel P hP mact).preimage (measurable_id.prodMk mr)
  have hA : AnalyticSet A := p₀.image_of_continuous continuous_fst
  have hAinv (x y : X) (h : E x y) (hx : x∈A) : y∈A := by
    obtain ⟨⟨s,z⟩,hs,rfl⟩ := hx
    exact ⟨(y,z),E.trans (E.symm h) hs,rfl⟩
  have hAU : A⊆U := by
    rintro x ⟨⟨s,z⟩,hs,rfl⟩
    apply (hr s).mp
    refine ⟨z,hsub hs,?_⟩
    have he : {g : G | (s,g • z)∈P}=univ := by
      apply eq_univ_of_forall
      intro g
      exact hsub (E.trans hs ((hred z (g • z)).mpr ⟨g,rfl⟩))
    change ¬IsMeagre {g : G | (s,g • z)∈P}
    rw [he]
    exact not_isMeagre_of_isOpen isOpen_univ ⟨1,trivial⟩
  obtain ⟨B,hAB,hBU,mB,hBinv⟩ := HKLColoring.exists_invariant_borel_separator hE hA
    hU.compl.analyticSet (fun x hx y hy h=>hy (hAU (hAinv x y h hx)))
  have hB : B⊆U := by
    intro x hx
    by_contra h
    exact (Set.disjoint_left.mp hBU) hx h
  refine ⟨B,r,mB,mr,fun x y h=>⟨fun e=>hBinv x e y h,fun e=>hBinv y e x (E.symm h)⟩,?_,?_⟩
  · intro z
    have hz : f z∈A := ⟨(f z,z),E.refl _,rfl⟩
    have hb := hAB hz
    have he : (f z,r (f z))∈positiveRelation (G:=G) P := hB hb
    exact ⟨hb,hSame _ _ _ _ he.1 (hsub (E.refl _)) (E.refl _)⟩
  · intro x hx y hy h
    have e : (x,r x)∈positiveRelation (G:=G) P := hB hx
    have e' : (y,r y)∈positiveRelation (G:=G) P := hB hy
    exact hSame _ _ _ _ e.1 e'.1 h

end
end InvariantsUniversality.BorelCategory

#print axioms InvariantsUniversality.BorelCategory.monotone_orbit_read_of_reduction
