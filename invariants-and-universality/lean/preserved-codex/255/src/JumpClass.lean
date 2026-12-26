import JumpPositive

open Set Filter Function TopologicalSpace MeasureTheory
open scoped Topology
open InvariantsUniversality.LeastSupports.IdealField

namespace InvariantsUniversality.LeastSupports.IdealJumpPortable

/-- Actual ideals on the class subtypes. Pulling back a set by
Subtype.val is intersection with that class. Compatibility says the
same class has one ideal, independently of the name used for it.
The test uses every additional standard Borel parameter space. -/
structure Target where
  Y : Type
  [top : TopologicalSpace Y]
  [pol : PolishSpace Y]
  [meas : MeasurableSpace Y]
  [borelY : BorelSpace Y]
  E : Setoid Y
  analytic : AnalyticSet {p : Y × Y | E.r p.1 p.2}
  small : ∀ y, Set (Set {z : Y // E.r y z})
  ideal : ∀ y, SigmaIdealField (fun _ : Unit => small y)
  proper : ∀ y, univ ∉ small y
  compat : ∀ y z, E.r y z → ∀ A : Set Y,
    (Subtype.val ⁻¹' A ∈ small y ↔ Subtype.val ⁻¹' A ∈ small z)
  ccc : ∀ y, BorelCCC (fun _ : Unit => small y) ()
  strong : ∀ D : Type, ∀ [MeasurableSpace D] [StandardBorelSpace D],
    ∀ B : Set (Y × D × Y), MeasurableSet B →
      MeasurableSet {p : Y × D | {z : {z : Y // E.r p.1 z} | (p.1,p.2,z.val) ∈ B} ∈ small p.1}

attribute [instance] Target.top Target.pol Target.meas Target.borelY

theorem analytic_pullback {X Y : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {A : Set Y} (ha : AnalyticSet A)
    {g : X → Y} (hg : Measurable g) : AnalyticSet (g ⁻¹' A) := by
  obtain ⟨Z,t,pol,f,hf,rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 ha
  let _ : MeasurableSpace Z := borel Z
  let _ : BorelSpace Z := ⟨rfl⟩
  let _ : StandardBorelSpace X := standardBorel_of_polish
  let _ : StandardBorelSpace Z := standardBorel_of_polish
  have m : MeasurableSet {p : X × Z | g p.1 = f p.2} :=
    measurableSet_eq_fun (hg.comp measurable_fst) (hf.measurable.comp measurable_snd)
  convert m.analyticSet_image measurable_fst
  ext x
  simp [eq_comm]

attribute [local instance] arrayPolish
namespace Target

variable (T : Target) {L : Type} [Countable L]

def represented (w : ℕ → T.Y) : Set (Quotient T.E) :=
  range (fun i => Quotient.mk T.E (w i))

def traces (f : CellBase L → ℕ → T.Y) (x : CellBase L) : Set (Set T.Y) :=
  {A | ∀ i, Subtype.val ⁻¹' A ∈ T.small (f x i)}

variable (f : CellBase L → ℕ → T.Y)

omit [Countable L] in
theorem trace_ideal : SigmaIdealField (T.traces f) where
  empty x i := (T.ideal (f x i)).empty ()
  down x _ _ sub h i := (T.ideal (f x i)).down () (preimage_mono sub) (h i)
  unions x A h i := by
    rw [preimage_iUnion]
    exact (T.ideal (f x i)).unions () _ (fun j => h j i)

omit [Countable L] in
theorem trace_mono {x y : CellBase L} (h : T.represented (f x) ⊆ T.represented (f y)) :
    T.traces f y ⊆ T.traces f x := by
  intro A hA i
  obtain ⟨j,hj⟩ := h (mem_range_self i)
  exact (T.compat (f y j) (f x i) (Quotient.exact hj) A).1 (hA j)

omit [Countable L] in
theorem trace_ccc (x : CellBase L) : BorelCCC (T.traces f) x :=
  countable_ccc (T.traces f) x (fun i => {y // T.E.r (f x i) y})
    (fun i => T.small (f x i)) (fun _ => Subtype.val) (fun _ => measurable_subtype_coe)
    (fun _ => Iff.rfl) (fun i => (T.ideal (f x i)).empty ()) (fun i => T.ccc (f x i))

theorem trace_test (hf : Measurable f) : BorelPositivity.{0} (T.traces f) := by
  intro D _ _ A ha
  let _ : StandardBorelSpace (CellBase L) := standardBorel_of_polish
  let B := (fun q : T.Y × (CellBase L × D) × T.Y => (q.2.1.1,q.2.1.2,q.2.2)) ⁻¹' A
  have mb : MeasurableSet B := ha.preimage
    ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))
  have h (i : ℕ) : MeasurableSet {q : CellBase L × D |
      Subtype.val ⁻¹' {y | (q.1,q.2,y) ∈ A} ∈ T.small (f q.1 i)} :=
    (T.strong (CellBase L × D) B mb).preimage
      ((((measurable_pi_apply i).comp hf).comp measurable_fst).prodMk measurable_id)
  have eq : {q : CellBase L × D | {y | (q.1,q.2,y) ∈ A} ∉ T.traces f q.1} =
      (⋂ i, {q : CellBase L × D |
        Subtype.val ⁻¹' {y | (q.1,q.2,y) ∈ A} ∈ T.small (f q.1 i)})ᶜ := by
    ext q
    simp only [traces,mem_ofPred_eq,mem_compl_iff,mem_iInter]
  rw [eq]
  exact (MeasurableSet.iInter h).compl

/-- The same class ideal is used for every entry of the list. -/
def entry (hf : Measurable f)
    (hom : ∀ x y, sameP x y → T.represented (f x) = T.represented (f y))
    (i : ℕ) : Field L where
  Y := T.Y
  top := T.top
  pol := T.pol
  meas := T.meas
  borelY := T.borelY
  I := T.traces f
  ideal := T.trace_ideal f
  inv := fun x y h => Set.Subset.antisymm
    (T.trace_mono f (hom x y h).superset) (T.trace_mono f (hom x y h).subset)
  ccc := T.trace_ccc f
  test := T.trace_test f hf
  R := {q | T.E.r (f q.1 i) q.2}
  analytic := analytic_pullback T.analytic
    ((((measurable_pi_apply i).comp hf).comp measurable_fst).prodMk measurable_snd)
  positive := by
    intro x h
    apply T.proper (f x i)
    exact (T.ideal (f x i)).down () (fun z _ => z.property) (h i)

end Target

end InvariantsUniversality.LeastSupports.IdealJumpPortable
