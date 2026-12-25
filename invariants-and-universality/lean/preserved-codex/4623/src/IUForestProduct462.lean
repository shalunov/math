import IUForestProductAssembly
import IUPrintedForestCanonization461Stock
import IUChapter4ClosedMeagerSpectrumStock

/-! Corollary 4.6.2, tf:forestproduct, in the Borel spectrum convention.
    The first assertion uses no kernels. The second also allows any number
    of rank-zero jumps, including a family consisting entirely of them. -/
namespace InvariantsUniversality.Chapter4.MeagerSpectrum
open Set Function MeasureTheory Ordinal Order Filter Topology TopologicalSpace Chapter4.Interval
open scoped Classical
noncomputable section
universe u v w

theorem Times.analytic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] {E : Chapter1.Relation X} {F : Chapter1.Relation Y}
    (a : AnalyticSet {p : X × X | E p.1 p.2}) (b : AnalyticSet {p : Y × Y | F p.1 p.2}) :
    AnalyticSet {p : (X × Y) × (X × Y) | Times E F p.1 p.2} := by
  let r := fun p : (X × Y) × (X × Y) => (p.1.1,p.2.1)
  let s := fun p : (X × Y) × (X × Y) => (p.1.2,p.2.2)
  have cr : Continuous r := continuous_fst.fst.prodMk continuous_snd.fst
  have cs : Continuous s := continuous_fst.snd.prodMk continuous_snd.snd
  exact BorelIndependence.analytic_inter (a.preimage cr) (b.preimage cs)

section Forest
variable {M : Type v} [Countable M] (F : PrintedForestDiagramSpec.{u,v} M)
    {Z : Type w} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Nonempty Z]

theorem forest_borel : BorelSpace F.Space := by
  let _ (m : M) : PolishSpace (Diagram (F.diagram m)) := by
    let _ := F.count m
    exact diagramPolish _
  let _ (m : M) : BorelSpace (Diagram (F.diagram m)) :=
    printedDiagram_hasBorel _ (F.count m)
  exact inferInstanceAs (BorelSpace (∀ m, Diagram (F.diagram m)))

/-- The nonempty forest assertion. The address schedule is the printed
    convention used by Theorem 4.6.1. The proof of the degree assertion
    below builds such schedules from countability alone. -/
theorem printed_forest_product_4_6_2 [Nonempty M]
    (tails : ∀ m (r : Rank (F.height m)) (h : IsSuccLimit r.1) n,
      ∃ q : Ordinal.{u}, ∃ d : ℕ,
        ((F.ladder m).stages r.1 h n).1 = ω*q + ((3*(d+1) : ℕ) : Ordinal.{u}))
    (E : Chapter1.Relation Z) (e : Equivalence E)
    (a : AnalyticSet {p : Z × Z | E p.1 p.2}) (hE : Retains E) :
    PolishSpace (Z × F.genericSpace) ∧ BorelSpace (Z × F.genericSpace) ∧
    Equivalence (Times E F.onGeneric) ∧
    AnalyticSet {p : (Z × F.genericSpace) × (Z × F.genericSpace) |
      Times E F.onGeneric p.1 p.2} ∧ Retains (Times E F.onGeneric) := by
  let _ := F.space_polish
  let _ := forest_borel F
  let _ := F.generic_polish
  refine ⟨inferInstance, inferInstance, Times.equivalence e F.onGeneric_equivalence,
    Times.analytic a F.onGeneric_borel.analyticSet, ?_⟩
  intro D mD nD
  let d : Z × F.genericSpace → Z × F.Space := Prod.map id Subtype.val
  have md : MeasurableEmbedding d :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe F.generic_gdelta.measurableSet)
  have hd : IsDenseInducing d :=
    (show IsDenseInducing (id : Z → Z) from ⟨IsInducing.id,surjective_id.denseRange⟩).prodMap
      (show IsDenseInducing (Subtype.val : F.genericSpace → F.Space) from
        ⟨IsInducing.subtypeVal,(dense_of_mem_residual F.genericSpace_residual).denseRange_val⟩)
  have n : ¬ IsMeagre (d '' D) := by
    intro hm
    apply nD
    have hh : d ⁻¹' (d '' D)ᶜ ∈ residual _ :=
      CategoryAbsorption.denseInducing_tendsto_residual hd hm
    simpa only [IsMeagre,preimage_compl,md.injective.preimage_image] using hh
  obtain ⟨W,oW,nW,B,gB,dB,_,h,_,mh,_,_,hD,hP,_⟩ :=
    F.printed_forest_canonization_4_6_1 tails
      (fun i : Empty => i.elim) (fun i : Empty => i.elim)
      (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
      (d '' D) (md.measurableSet_image' mD).baireMeasurableSet n
  exact product_reduction F hE D oW nW gB dB h mh hD
    (fun p q m => hP p q m _ le_rfl)

end Forest

section Degrees
variable {M : Type v} [Countable M] (L : M → LadderSystem.{u}) (a : M → Ordinal.{u})
    {X : Type*} [MeasurableSpace X] {R : Chapter1.Relation X}

theorem InSpectrum.times_zero (hR : InSpectrum.{w} R) (hz : ∀ m, a m = 0) :
    InSpectrum.{w} (Times R (Jumps L a)) := by
  cases isEmpty_or_nonempty M with
  | inl hempty => exact hR.times_empty_jumps L a
  | inr hnonempty =>
    obtain ⟨Z,t,m,n,p,b,E,e,an,r,f,g⟩ := hR
    obtain ⟨cp,ch⟩ := printed_zero_presentation_4_4_1
    obtain ⟨d,u⟩ := zero_degree L a hz
    have aq : AnalyticSet {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = p.2} :=
      (isClosed_eq continuous_fst continuous_snd).analyticSet
    exact ⟨Z × (ℕ → Bool),inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      Times E (@Eq (ℕ → Bool)), Times.equivalence e ⟨Eq.refl,Eq.symm,Eq.trans⟩,
      Times.analytic an aq, r.times_cantor ch, Times.reduces f d, Times.reduces g u⟩

/-- Use Corollary 4.4.1 separately at each positive height, with
    Theorem 4.2.2 providing each printed address schedule. -/
theorem InSpectrum.times_positive (hR : InSpectrum.{w} R) (hc : ∀ m, Countable (Iio (a m)))
    (hp : ∀ m, 0 < a m) : InSpectrum.{max (u+1) v w} (Times R (Jumps L a)) := by
  obtain ⟨Z,t,m,n,p,b,E,e,an,r,f,g⟩ := hR
  let T (j : M) := instantiatedPrintedIntervalTheorem (a j) (hc j)
  let F : PrintedForestDiagramSpec.{u,v} M :=
    ⟨a,fun j => (T j).L, fun j => (T j).schedule,hc,hp⟩
  let _ := F.space_polish
  let _ := forest_borel F
  let _ := F.generic_polish
  let _ := F.generic_nonempty
  have hE : Retains (Times E F.onGeneric) := by
    cases isEmpty_or_nonempty M with
    | inl hempty => exact F.empty_product r
    | inr hnonempty =>
      exact (printed_forest_product_4_6_2 F (fun j => (T j).finiteTails) E e an r).2.2.2.2
  have deg (j : M) := (printed_positive_presentation_4_4_1 (T j) (hc j) (hp j)).2.2
  obtain ⟨d,u⟩ := degree_of_each L F deg
  exact ⟨Z × F.genericSpace,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    Times E F.onGeneric,Times.equivalence e F.onGeneric_equivalence,
    Times.analytic an F.onGeneric_borel.analyticSet,hE,Times.reduces f d,Times.reduces g u⟩

/-- Corollary 4.6.2, degree assertion. The first factor can be any member
    of the meager spectrum. Jumps here are FS, including J₀ (Cantor
    equality), and the ladder system is arbitrary in each coordinate. -/
theorem printed_meager_spectrum_product_4_6_2 [Nonempty M] (hR : InSpectrum.{w} R)
    (hc : ∀ m, Countable (Iio (a m))) :
    InSpectrum.{max (u+1) v w} (Times R (Jumps L a)) := by
  let P (i : M) := a i = 0
  have first := hR.times_zero (fun i : Subtype P => L i) (fun i => a i) (fun i => i.property)
  exact assemble L a R P (first.times_positive (fun i : {m // ¬P m} => L i) (fun i => a i)
    (fun i => hc i) (fun i => pos_iff_ne_zero.mpr i.property))

end Degrees
end
#print axioms printed_forest_product_4_6_2
#print axioms printed_meager_spectrum_product_4_6_2
end InvariantsUniversality.Chapter4.MeagerSpectrum
