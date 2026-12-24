import IUEndUniversalVisiblePrefixUpper

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
noncomputable section
universe u v f o

/-- No descriptive selection is needed to count positive disjoint
class reads: test one representative of each actual quotient class. -/
theorem endUniversal_countable_positive_observations
    {X : Type f} {Ω : Type o} [MeasurableSpace Ω] (K : Setoid X)
    (A : X→Set Ω) (mA : ∀ x,MeasurableSet (A x))
    (dA : ∀ x y,¬K.r x y→Disjoint (A x) (A y))
    (μ : Measure Ω) [IsFiniteMeasure μ] (pos : ∀ x,0<μ (A x)) :
    Countable (Quotient K) := by
  let B (c : Quotient K) := A (Quotient.out c)
  have hD (c d : Quotient K) (h : c≠d) : Disjoint (B c) (B d) := by
    apply dA _ _
    intro rel
    exact h ((Quotient.out_eq c).symm.trans ((Quotient.sound rel).trans (Quotient.out_eq d)))
  have count := Measure.countable_meas_pos_of_disjoint_iUnion (μ:=μ) (As:=B)
    (fun c=>mA (Quotient.out c)) hD
  have e : {c : Quotient K | 0<μ (B c)}=Set.univ := Set.eq_univ_of_forall (fun c=>pos (Quotient.out c))
  exact countable_univ_iff.1 (e ▸ count)

theorem endUniversal_visible_of_positive_cuts
    {a : Ordinal.{u}} {X : Type f} {Ω : Type o} [MeasurableSpace Ω]
    {J : Type v} (L : LadderSystem.{u}) (f : X→(FS L a).carrier)
    (U : Set J) (j : J→Ordinal.{u}) (hj : ∀ i,j i≤a)
    (A : J→X→Set Ω) (mA : ∀ i x,MeasurableSet (A i x))
    (disj : ∀ i x y,¬BankPrefix L a (j i) (f x) (f y)→Disjoint (A i x) (A i y))
    (q : U→Measure Ω) (fin : ∀ i,IsFiniteMeasure (q i)) (pos : ∀ i x,0<q i (A i.val x)) :
    EndUniversalVisibleBelow L f (Chapter1.cut j U) := by
  intro r hr
  have has : ∃ i∈U,r.1<j i := by
    by_contra hn
    have le : ∀ i∈U,j i≤r.1 := fun i hi=>le_of_not_gt (fun h=>hn ⟨i,hi,h⟩)
    exact hr.not_ge ((Chapter1.cut_le_iff hj U).2 le)
  obtain ⟨i,hi,hr'⟩ := has
  let K : Setoid X := ⟨fun x y=>BankPrefix L a (j i) (f x) (f y),(bankPrefixEquiv L a (j i)).comap f⟩
  let T := endUniversalRosterSetoid L f r
  let _ : IsFiniteMeasure (q ⟨i,hi⟩) := fin ⟨i,hi⟩
  let _ : Countable (Quotient K) := endUniversal_countable_positive_observations K (A i) (mA i) (disj i)
    (q ⟨i,hi⟩) (pos ⟨i,hi⟩)
  let lift : Quotient K→Quotient T := Quotient.map id (fun _ _ h=>h r hr')
  have un : Surjective lift := by
    intro y
    induction y using Quotient.inductionOn with
    | _ x => exact ⟨Quotient.mk K x,rfl⟩
  exact un.countable

/-- Any bank of genuine disjoint positive reads over the original prefix
kernels bounds the full displayed degree by the remaining jump. This is
a single Borel map on the whole tested domain, even with varying prefixes. -/
theorem endUniversal_positive_cut_upper
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
    {X : Type f} [MeasurableSpace X] [Nonempty X] {Ω : Type o} [MeasurableSpace Ω]
    {J : Type v} (L : LadderSystem.{u}) (f : X→(FS L a).carrier) (mf : Measurable f)
    (U : Set J) (j : J→Ordinal.{u}) (hj : ∀ i,j i≤a)
    (A : J→X→Set Ω) (mA : ∀ i x,MeasurableSet (A i x))
    (disj : ∀ i x y,¬BankPrefix L a (j i) (f x) (f y)→Disjoint (A i x) (A i y))
    (q : U→Measure Ω) (fin : ∀ i,IsFiniteMeasure (q i)) (pos : ∀ i x,0<q i (A i.val x)) :
    Reads (fun x y=>(FS L a).rel (f x) (f y)) (FS L (a-Chapter1.cut j U)) :=
  endUniversal_visible_prefix_upper L hc ha f mf _
    (endUniversal_visible_of_positive_cuts L f U j hj A mA disj q fin pos)

#print axioms endUniversal_countable_positive_observations
#print axioms endUniversal_positive_cut_upper

end
end InvariantsUniversality.Chapter18
