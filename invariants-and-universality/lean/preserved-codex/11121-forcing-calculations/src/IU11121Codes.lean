import MeasureGeometry
import Mathlib.Probability.Independence.InfinitePi

/-! Carlson §§1–2, countable operations (ρ = ω₁). Exact Baire supports
and a support theorem for the published event measure algebra. -/
open MeasureTheory Set Filter Function
open InvariantsAndUniversality.MeasureGeometry
namespace IU11121.Carlson

inductive Code (A : Type)
  | zero
  | atom (a : A)
  | neg (c : Code A)
  | join (c : ℕ → Code A)

variable {X Y A J : Type}

def value (g : A → Set X) : Code A → Set X
  | .zero => ∅
  | .atom a => g a
  | .neg c => (value g c)ᶜ
  | .join f => ⋃ i, value g (f i)

theorem measurable_value [MeasurableSpace X] (g : A → Set X)
    (h : ∀ a, MeasurableSet (g a)) (c : Code A) : MeasurableSet (value g c) := by
  induction c with
  | zero => exact MeasurableSet.empty
  | atom a => exact h a
  | neg _ ih => exact ih.compl
  | join _ ih => exact MeasurableSet.iUnion ih

theorem value_preimage (g : A → Set X) (u : Y → X) (c : Code A) :
    u ⁻¹' value g c = value (fun a => u ⁻¹' g a) c := by
  induction c with
  | zero | atom => rfl
  | neg c ih => rw [value,value,preimage_compl,ih]
  | join f ih => rw [value,value,preimage_iUnion]; simp only [ih]

theorem value_congr [MeasurableSpace X] (μ : Measure X) (g h : A → Set X)
    (e : ∀ a, g a =ᵐ[μ] h a) (c : Code A) : value g c =ᵐ[μ] value h c := by
  induction c with
  | zero => exact EventuallyEq.rfl
  | atom a => exact e a
  | neg c ih =>
    filter_upwards [ih] with x hx
    exact propext (not_congr (iff_of_eq hx))
  | join f ih =>
    have u : ∀ᵐ x ∂μ, ∀ n, value g (f n) x = value h (f n) x :=
      eventually_countable_forall.mpr ih
    filter_upwards [u] with x hx
    exact propext (mem_iUnion.trans ((exists_congr fun n => iff_of_eq (hx n)).trans mem_iUnion.symm))

theorem coded (g : A → Set X) (D : Set X) :
    MeasurableSet[MeasurableSpace.generateFrom (range g)] D ↔ ∃ c, value g c = D := by
  constructor
  · apply MeasurableSpace.generateFrom_induction (range g) (fun t _ => ∃ c, value g c = t)
    · rintro _ ⟨a,rfl⟩ _
      exact ⟨.atom a,rfl⟩
    · exact ⟨.zero,rfl⟩
    · rintro _ _ ⟨c,rfl⟩
      exact ⟨.neg c,rfl⟩
    · intro s _ h
      choose f hf using h
      exact ⟨.join f,by simp only [value,hf]⟩
  · rintro ⟨c,rfl⟩
    let _ := MeasurableSpace.generateFrom (range g)
    exact measurable_value g (fun a => MeasurableSpace.measurableSet_generateFrom (show g a ∈ range g from ⟨a,rfl⟩)) c

def Supports (s : Set J) (D : Set (J → X)) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → (x ∈ D ↔ y ∈ D)

theorem supports_value {g : A → Set (J → X)}
    (h : ∀ a, ∃ s : Set J, s.Countable ∧ Supports s (g a)) (c : Code A) :
    ∃ s : Set J, s.Countable ∧ Supports s (value g c) := by
  induction c with
  | zero => exact ⟨∅,countable_empty,fun _ _ _ => Iff.rfl⟩
  | atom a => exact h a
  | neg c ih =>
    obtain ⟨s,count,e⟩ := ih
    exact ⟨s,count,fun x y f => not_congr (e x y f)⟩
  | join f ih =>
    choose s count e using ih
    refine ⟨⋃ i, s i,countable_iUnion count,?_⟩
    intro x y eq
    rw [value,mem_iUnion,mem_iUnion]
    exact exists_congr fun i => e i x y (fun j hj => eq j (mem_iUnion.mpr ⟨i,hj⟩))

variable [MeasurableSpace X]
theorem baire_support (D : Set (J → X)) (mD : MeasurableSet D) :
    ∃ s : Set J, s.Countable ∧ Supports s D := by
  let C := measurableCylinders (fun _ : J => X)
  let g : C → Set (J → X) := Subtype.val
  have e : range g = C := Subtype.range_coe
  have gen : MeasurableSpace.generateFrom (range g) = MeasurableSpace.pi := by
    rw [e]
    exact generateFrom_measurableCylinders
  obtain ⟨c,rfl⟩ := (coded g D).mp (gen.symm ▸ mD)
  apply supports_value _ c
  intro a
  let F := measurableCylinders.finset a.property
  refine ⟨F,F.countable_toSet,?_⟩
  intro x y h
  change x ∈ a.val ↔ y ∈ a.val
  rw [measurableCylinders.eq_cylinder a.property,mem_cylinder,mem_cylinder]
  have eq : F.restrict x = F.restrict y := funext fun i => h i.val i.property
  exact eq ▸ Iff.rfl

theorem algebra_support (μ : Measure (J → X)) (b : EventMeasureAlgebra μ) :
    ∃ (s : Set J) (D : Set (J → X)), s.Countable ∧ Supports s D ∧
      MeasurableSet D ∧ b.val = μ.restrict D := by
  obtain ⟨s,h,e⟩ := baire_support _ (EventMeasureAlgebra.rep_measurable b)
  exact ⟨s,_,h,e,EventMeasureAlgebra.rep_measurable b,EventMeasureAlgebra.rep_restrict b⟩

/-- Realize the support by an actual product-measurable restricted event. -/
theorem factor [Nonempty X] (D : Set (J → X)) (mD : MeasurableSet D) :
    ∃ (s : Set J) (B : Set (s → X)), s.Countable ∧ MeasurableSet B ∧
      D = s.domRestrict ⁻¹' B := by
  classical
  obtain ⟨s,hs,h⟩ := baire_support D mD
  let extend := fun (v : s → X) (i : J) => if hi : i ∈ s then v ⟨i,hi⟩ else Classical.arbitrary X
  have me : Measurable extend := by
    apply Measurable.of_eval
    intro i
    by_cases e : i ∈ s
    · simp only [extend,dite_eq_left e]
      exact measurable_pi_apply _
    · simp only [extend,dite_eq_right e]
      exact measurable_const
  refine ⟨s,extend ⁻¹' D,hs,mD.preimage me,?_⟩
  ext x
  exact h x (extend (s.domRestrict x)) (fun i hi => by simp [extend,hi])

#print axioms algebra_support
end IU11121.Carlson
