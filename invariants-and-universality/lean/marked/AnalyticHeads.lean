module

public import TerminalArms
public import AnalyticHull
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

open Set MeasureTheory

namespace InvariantsUniversality.HKLTerminal

abbrev Raw (n : ℕ) := (Word n → Baire) × (Wire n → Baire)

def RawEdges {X : Type*} (D : Diagram X) (n : ℕ) : Set (Raw n) :=
  {a | ∀ w, D.edge (birth n w) (a.2 w) =
    (D.point (a.1 (ports D n w).1),D.point (a.1 (ports D n w).2))}

def RawLive {X : Type*} (D : Diagram X) {n : ℕ} (p : Global n) (F : Setoid X) (Y : Set X) :
    Set (Raw n) :=
  RawEdges D n ∩ {a | ∀ s (j : Fin n), a.1 s j.val = p.vertex s j} ∩
    {a | ∀ w (j : Fin n), a.2 w j.val = p.wire w j} ∩
    {a | ∀ s t, F (D.point (a.1 s)) (D.point (a.1 t))} ∩
    {a | ∀ s, D.point (a.1 s) ∈ Y}

theorem isClosed_rawEdges {X : Type*} [TopologicalSpace X] [T2Space X]
    (D : Diagram X) (n : ℕ) (hp : Continuous D.point) (he : ∀ k, Continuous (D.edge k)) :
    IsClosed (RawEdges D n) := by
  rw [show RawEdges D n = ⋂ w : Wire n, {a | D.edge (birth n w) (a.2 w) =
    (D.point (a.1 (ports D n w).1),D.point (a.1 (ports D n w).2))} by ext; simp [RawEdges]]
  refine isClosed_iInter fun w => isClosed_eq
    ((he _).comp ((continuous_apply w).comp continuous_snd)) ?_
  exact (hp.comp ((continuous_apply (ports D n w).1).comp continuous_fst)).prodMk
    (hp.comp ((continuous_apply (ports D n w).2).comp continuous_fst))

theorem measurableSet_rawLive {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (D : Diagram X) (hp : Continuous D.point)
    (he : ∀ k, Continuous (D.edge k)) {n : ℕ} (p : Global n) {F : Setoid X} {Y : Set X}
    (hF : MeasurableSet (HKLColoring.graphOf F)) (hY : MeasurableSet Y) :
    MeasurableSet (RawLive D p F Y) := by
  have hv (s : Word n) : Measurable (fun a : Raw n => a.1 s) :=
    (measurable_pi_apply s).comp measurable_fst
  have hw (w : Wire n) : Measurable (fun a : Raw n => a.2 w) :=
    (measurable_pi_apply w).comp measurable_snd
  have hv0 : MeasurableSet {a : Raw n | ∀ s (j : Fin n), a.1 s j.val = p.vertex s j} := by
    rw [show {a : Raw n | ∀ s (j : Fin n), a.1 s j.val = p.vertex s j} =
      ⋂ s : Word n, ⋂ j : Fin n, {a | a.1 s j.val = p.vertex s j} by ext; simp]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun ((measurable_pi_apply j.val).comp (hv s)) measurable_const
  have hw0 : MeasurableSet {a : Raw n | ∀ w (j : Fin n), a.2 w j.val = p.wire w j} := by
    rw [show {a : Raw n | ∀ w (j : Fin n), a.2 w j.val = p.wire w j} =
      ⋂ w : Wire n, ⋂ j : Fin n, {a | a.2 w j.val = p.wire w j} by ext; simp]
    exact MeasurableSet.iInter fun w => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun ((measurable_pi_apply j.val).comp (hw w)) measurable_const
  have hF0 : MeasurableSet {a : Raw n | ∀ s t, F (D.point (a.1 s)) (D.point (a.1 t))} := by
    rw [show {a : Raw n | ∀ s t, F (D.point (a.1 s)) (D.point (a.1 t))} =
      ⋂ s : Word n, ⋂ t : Word n, {a | F (D.point (a.1 s)) (D.point (a.1 t))} by ext; simp]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun t =>
      hF.preimage ((hp.measurable.comp (hv s)).prodMk (hp.measurable.comp (hv t)))
  have hY0 : MeasurableSet {a : Raw n | ∀ s, D.point (a.1 s) ∈ Y} := by
    rw [show {a : Raw n | ∀ s, D.point (a.1 s) ∈ Y} =
      ⋂ s : Word n, {a | D.point (a.1 s) ∈ Y} by ext; simp]
    exact MeasurableSet.iInter fun s => hY.preimage (hp.measurable.comp (hv s))
  exact ((((isClosed_rawEdges D n hp he).measurableSet.inter hv0).inter hw0).inter hF0).inter hY0

/-- The exact head sets in Lemmas 6 and 8 are analytic projections of the
local witnesses. The wire equations are closed in the raw Polish space of
arrays, even if the target's product sigma algebra is not its Borel one. -/
theorem analytic_headSet {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (D : Diagram X) (hp : Continuous D.point)
    (he : ∀ k, Continuous (D.edge k)) {n : ℕ} (p : Global n) {F : Setoid X} {Y : Set X}
    (hF : MeasurableSet (HKLColoring.graphOf F)) (hY : MeasurableSet Y) (i : Bool) :
    AnalyticSet (HeadSet D p F Y i) := by
  let f (a : Raw n) := D.point (a.1 (D.head n i))
  have hfc : Continuous f := hp.comp ((continuous_apply _).comp continuous_fst)
  have hh : HeadSet D p F Y i = f '' RawLive D p F Y := by
    ext x
    constructor
    · rintro ⟨l,hl,rfl⟩
      exact ⟨(l.vertex,l.wire),⟨⟨⟨⟨l.edge_eq,hl.vertexPrefix⟩,hl.wirePrefix⟩,
        hl.oneClass⟩,hl.live⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,⟨⟨⟨⟨heq,hv⟩,hw⟩,hclass⟩,hy⟩,rfl⟩
      exact ⟨⟨a,b,heq⟩,⟨hv,hw,hclass,hy⟩,rfl⟩
  rw [hh]
  have : Countable (Word n ⊕ Wire n) := inferInstance
  have : PolishSpace ((Word n ⊕ Wire n) → Baire) := inferInstance
  have : PolishSpace (Raw n) :=
    (Homeomorph.sumPiEquivProdPi (Word n) (Wire n) (fun _ => Baire)).symm.isClosedEmbedding.polishSpace
  have : BorelSpace (Word n → Baire) := inferInstance
  have : BorelSpace (Wire n → Baire) := inferInstance
  have : SecondCountableTopology (Word n → Baire) := inferInstance
  have : BorelSpace (Raw n) := Prod.borelSpace
  exact (measurableSet_rawLive D hp he p hF hY).analyticSet.image_of_continuous hfc

/-- The Borel cut for an even terminal approximation, on the actual
head set. Uses the previously checked analytic independent-hull theorem. -/
theorem exists_even_terminal_borel_cut
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (hX : AnalyticSet (univ : Set X)) (D : Diagram X) (hp : Continuous D.point)
    (he : ∀ k, Continuous (D.edge k)) {n : ℕ} {p : Global n} {F : Setoid X} {Y : Set X}
    (hF : MeasurableSet (HKLColoring.graphOf F)) (hY : MeasurableSet Y)
    {G : Set (X × X)} (hGa : AnalyticSet G) (hGs : ∀ x y, (x,y) ∈ G → (y,x) ∈ G)
    (hhead : D.head n false = D.head n true) (hG : Set.range (D.edge n) = G)
    (ht : Terminal D p F Y) :
    ∃ B : Set X, HeadSet D p F Y false ⊆ B ∧ MeasurableSet B ∧
      HKLColoring.RelIndependent (HKLColoring.graphOf F ∩ G) B := by
  refine HKLColoring.exists_measurable_independent_hull hX
    (analytic_headSet D hp he p hF hY false)
    (HKLColoring.analytic_inter (HKLColoring.analytic_of_product_measurable_on_analytic_space hX hF) hGa)
    (fun x y h => ⟨F.symm h.1,hGs x y h.2⟩) ?_
  intro x hx y hy h
  exact terminal_even_heads_independent hhead hG ht x hx y hy h.1 h.2

/-- The Borel invariant separator for an odd terminal approximation.
Taking one bit of this separator in a refined classifier separates the
two literal head ranges without ever separating E-equivalent points. -/
theorem exists_odd_terminal_invariant_separator
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (D : Diagram X) (hp : Continuous D.point) (he : ∀ k, Continuous (D.edge k))
    {n : ℕ} {p : Global n} {E F : Setoid X} {Y : Set X} (hEF : E ≤ F)
    (hE : AnalyticSet (HKLColoring.graphOf E))
    (hF : MeasurableSet (HKLColoring.graphOf F)) (hY : MeasurableSet Y)
    (hRange : Set.range (D.edge n) = HKLColoring.graphOf E) (ht : Terminal D p F Y) :
    ∃ B : Set X, HeadSet D p F Y false ⊆ B ∧ Disjoint B (HeadSet D p F Y true) ∧
      MeasurableSet B ∧ ∀ x ∈ B, ∀ y, E x y → y ∈ B :=
  HKLColoring.exists_invariant_borel_separator hE (analytic_headSet D hp he p hF hY false)
    (analytic_headSet D hp he p hF hY true) (terminal_odd_heads_discrete hEF hRange ht)

end InvariantsUniversality.HKLTerminal

end

