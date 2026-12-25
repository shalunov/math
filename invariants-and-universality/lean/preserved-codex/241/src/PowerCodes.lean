import PowerDefs
import IUAnalyticBairePullback
import Mathlib.Data.Nat.Pairing

/-! Continuity and coding of the tuple of class closures, §2.4.1, lines 912–914 and 928–931. -/
namespace InvariantsUniversality.ThirdPower

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology

universe u v

/-- Countably many tests with the Baire property are relatively open on one dense Gδ. -/
private theorem open_tests {A I : Type*} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] [Countable I] (T : I → Set A)
    (h : ∀ i, BaireMeasurableSet (T i)) :
    ∃ C : Set A, MeasurableSet C ∧ C ∈ residual A ∧
      ∀ i, ∃ V : Set A, IsOpen V ∧ T i ∩ C = V ∩ C := by
  choose V hV e using fun i => (h i).residualEq_isOpen
  have hr : {x | ∀ i, x ∈ T i ↔ x ∈ V i} ∈ residual A :=
    eventually_countable_forall.mpr fun i => eventuallyEqSet_iff.mp (e i)
  obtain ⟨C, sub, g, d⟩ := mem_residual.mp hr
  refine ⟨C, g.measurableSet, residual_of_dense_Gδ g d, fun i => ⟨V i, hV i, ?_⟩⟩
  ext x
  exact and_congr_left fun hx => sub hx i

/-- The initial continuity restriction can be taken Borel and comeager. -/
theorem borel_continuousOn {A : Type u} {B : Type v} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [PolishSpace B]
    [MeasurableSpace B] [BorelSpace B] {f : A → B} (hf : Measurable f) :
    ∃ C : Set A, MeasurableSet C ∧ C ∈ residual A ∧ ContinuousOn f C := by
  obtain ⟨U, basis⟩ := exists_seq_basis B
  obtain ⟨C, hm, hr, ht⟩ := open_tests (fun i => f ⁻¹' U i) fun i =>
    (hf (basis.isOpen (mem_range_self i)).measurableSet).baireMeasurableSet
  refine ⟨C, hm, hr, basis.continuousOn_iff.mpr ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ht i

variable {X : Type u} {E : X → X → Prop}

/-- Bit (i,j) says whether the class at i hits the j-th basic open. -/
noncomputable def hitCode (E : X → X → Prop) (U : ℕ → Set X) (t : ℕ → X) (n : ℕ) : Bool :=
  decide ((U (Nat.unpair n).2 ∩ {y | E y (t (Nat.unpair n).1)}).Nonempty)

theorem hitCode_invariant (e : Equivalence E) (U : ℕ → Set X) {t s : ℕ → X}
    (h : power E t s) : hitCode E U t = hitCode E U s := by
  have he (i : ℕ) : {y | E y (t i)} = {y | E y (s i)} := by
    ext y
    exact ⟨fun hy => e.trans hy (h i), fun hy => e.trans hy (e.symm (h i))⟩
  funext n
  simp only [hitCode, he]

variable [TopologicalSpace X]

theorem hitCode_determines {U : ℕ → Set X} (basis : IsTopologicalBasis (range U))
    {t s : ℕ → X} (h : hitCode E U t = hitCode E U s) (i : ℕ) :
    cls E (t i) = cls E (s i) := by
  have agree (j : ℕ) :
      (U j ∩ {y | E y (t i)}).Nonempty ↔ (U j ∩ {y | E y (s i)}).Nonempty := by
    simpa [hitCode] using congrFun h (Nat.pair i j)
  ext x
  simp only [cls, basis.mem_closure_iff, forall_mem_range, agree]

variable [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The projection uses E itself. No Borel hypothesis on the closure map is needed. -/
theorem analytic_hit (m : MeasurableSet {p : X × X | E p.1 p.2})
    (i : ℕ) {V : Set X} (hv : IsOpen V) :
    AnalyticSet {t : ℕ → X | (V ∩ {y | E y (t i)}).Nonempty} := by
  let S : Set ((ℕ → X) × X) := {p | p.2 ∈ V ∧ E p.2 (p.1 i)}
  have hS : MeasurableSet S := (hv.measurableSet.preimage measurable_snd).inter
    (m.preimage (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)))
  have he : {t : ℕ → X | (V ∩ {y | E y (t i)}).Nonempty} = Prod.fst '' S := by
    ext t
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(t, y), hy, rfl⟩
    · rintro ⟨⟨t, y⟩, hy, rfl⟩
      exact ⟨y, hy⟩
  rw [he]
  exact hS.analyticSet.image_of_continuous continuous_fst

theorem hitCode_continuousOn (m : MeasurableSet {p : X × X | E p.1 p.2})
    {U : ℕ → Set X} (basis : IsTopologicalBasis (range U)) :
    ∃ C : Set (ℕ → X), MeasurableSet C ∧ C ∈ residual (ℕ → X) ∧
      ContinuousOn (hitCode E U) C := by
  let T (p : ℕ × Bool) := {t | hitCode E U t p.1 = p.2}
  have bp (p : ℕ × Bool) : BaireMeasurableSet (T p) := by
    have b := Chapter4.AnalyticBaire.analytic_baire
      (analytic_hit m (Nat.unpair p.1).1 (basis.isOpen (mem_range_self (Nat.unpair p.1).2)))
    rcases p with ⟨n, _ | _⟩
    · simpa [T, hitCode, compl_ofPred] using b.compl
    · simpa [T, hitCode] using b
  obtain ⟨C, hm, hr, ht⟩ := open_tests T bp
  refine ⟨C, hm, hr, continuousOn_pi.mpr fun n =>
    (isTopologicalBasis_singletons Bool).continuousOn_iff.mpr ?_⟩
  rintro _ ⟨b, rfl⟩
  exact ht (n, b)

/-- A single Borel copy fixes every coordinate closure simultaneously. -/
theorem fixedClosures (e : Equivalence E) (m : MeasurableSet {p : X × X | E p.1 p.2})
    (emb : Embeds (power E)) (d : Perp (power E) (@Eq (ℕ → Bool))) :
    ∃ r : (ℕ → X) → (ℕ → X), Measurable r ∧ Red (power E) (power E) r ∧
      ∀ x y i, cls E (r x i) = cls E (r y i) := by
  obtain ⟨U, basis⟩ := exists_seq_basis X
  obtain ⟨C, hm, hr, hc⟩ := hitCode_continuousOn m basis
  obtain ⟨a, ca, ra, ha⟩ := emb C hm hr
  have inv : Hom (power E) Eq (hitCode E U ∘ a) :=
    fun x y h => hitCode_invariant e U ((ra x y).mp h)
  obtain ⟨b, mb, rb, hb⟩ := d _ (hc.comp_continuous ca ha).measurable inv
  exact ⟨a ∘ b, ca.measurable.comp mb, fun x y => (rb x y).trans (ra _ _),
    fun x y => hitCode_determines basis (hb x y)⟩

end InvariantsUniversality.ThirdPower
