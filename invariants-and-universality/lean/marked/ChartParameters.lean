module

public import FiniteTable
public import Parameterized

@[expose] public section

open Set Function Filter MeasureTheory
open scoped Topology

set_option linter.style.haveILetI false

namespace InvariantsUniversality.ChartTable

open CubeTrace

def DiscreteClass {X : Type*} (F : X → X → Prop) (x : X) := {y : X // F x y}

instance {X : Type*} (F : X → X → Prop) (x : X) : TopologicalSpace (DiscreteClass F x) := ⊥
instance {X : Type*} (F : X → X → Prop) (x : X) : DiscreteTopology (DiscreteClass F x) := ⟨rfl⟩

def DiscreteClass.val {X : Type*} {F : X → X → Prop} {x : X} (v : DiscreteClass F x) : X :=
  Subtype.val v

theorem DiscreteClass.val_injective {X : Type*} {F : X → X → Prop} {x : X} :
     Injective (DiscreteClass.val (F := F) (x := x)) := fun _ _ h => Subtype.ext h

def enumerateFrom {X : Type*} {F : X → X → Prop} {e : ℕ → X → X} {x a : X}
    (ha : F x a) (hF : Equivalence F) (he : ∀ x y, F x y ↔ ∃ k, e k x = y)
    (j : ℕ) : DiscreteClass F x :=
  ⟨e j a, hF.trans ha ((he _ _).mpr ⟨_,rfl⟩)⟩

theorem enumerateFrom_surjective {X : Type*} {F : X → X → Prop} {e : ℕ → X → X}
    {x a : X} (ha : F x a) (hF : Equivalence F) (he : ∀ x y, F x y ↔ ∃ k, e k x = y) :
    Surjective (enumerateFrom ha hF he) := by
  intro y
  have hy : F x y.val := Subtype.property y
  obtain ⟨j,hj⟩ := (he _ _).mp (hF.trans (hF.symm ha) hy)
  exact ⟨j, DiscreteClass.val_injective hj⟩

def evalRows {X : ℕ → Type*} (e : ∀ i, ℕ → X i → X i)
    (a : ∀ i, X i) (z : ℕ → ℕ) : ∀ i, X i :=
  fun i => e i (z i) (a i)

/-- Different enumerations of the same actual orbit support produce exactly the
same trace at matching actual prefixes. The global label is restricted to the
product of the discrete classes, not to the original ambient topology. -/
theorem trace_eq_of_matching_prefix
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {F : ∀ i, X i → X i → Prop} (hF : ∀ i, Equivalence (F i))
    (hcnt : ∀ i x, {y | F i x y}.Countable)
    {e : ∀ i, ℕ → X i → X i} (he : ∀ i x y, F i x y ↔ ∃ j, e i j x = y)
    {x a b : ∀ i, X i} (ha : ∀ i, F i (x i) (a i)) (hb : ∀ i, F i (x i) (b i))
    {L : (∀ i, X i) → JPCube.Cantor} (hL : Measurable L) (k : ℕ) {n : ℕ}
    {s t : Indices n} (hm : decode e (fun i => a i.val) s = decode e (fun i => b i.val) t) :
    trace (L ∘ evalRows e a) k s ↔ trace (L ∘ evalRows e b) k t := by
  let Row (i : ℕ) := DiscreteClass (F i) (x i)
  letI : ∀ i, MeasurableSpace (Row i) := fun i => borel _
  letI : ∀ i, BorelSpace (Row i) := fun _ => ⟨rfl⟩
  letI : MeasurableSpace (∀ i, Row i) := borel _
  haveI : BorelSpace (∀ i, Row i) := ⟨rfl⟩
  let ff (v : ∀ i, Row i) := L (fun i => (v i).val)
  have hf : Measurable ff := by
    apply hL.comp
    apply measurable_pi_iff.mpr
    intro i
    have hi : Measurable (DiscreteClass.val (F := F i) (x := x i)) := by
      haveI : Countable (Row i) := (hcnt i (x i)).to_subtype
      haveI : MeasurableSingletonClass (Row i) :=
        ⟨fun _ => IsOpen.measurableSet (isOpen_discrete _)⟩
      exact measurable_of_countable _
    have happ : @Measurable (∀ i, Row i) (Row i) (borel _) (borel _) (fun v => v i) :=
      (continuous_apply i).measurable
    exact hi.comp happ
  let ea (i : ℕ) := enumerateFrom (ha i) (hF i) (he i)
  let eb (i : ℕ) := enumerateFrom (hb i) (hF i) (he i)
  have hsa i : Surjective (ea i) := enumerateFrom_surjective (ha i) (hF i) (he i)
  have hsb i : Surjective (eb i) := enumerateFrom_surjective (hb i) (hF i) (he i)
  have hpref : (fun i : Fin n => ea i.val (s i)) = (fun i : Fin n => eb i.val (t i)) :=
    funext fun i => DiscreteClass.val_injective (congrFun hm i)
  change trace (ff ∘ Pi.map ea) k s ↔ trace (ff ∘ Pi.map eb) k t
  rw [trace_countable_chart ea hsa hf, trace_countable_chart eb hsb hf, hpref]

private theorem measurable_varyingIndex {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {v : ℕ → A → B} (hv : ∀ j, Measurable (v j))
    {j : A → ℕ} (hj : Measurable j) :
    Measurable (fun x => v (j x) x) := by
  intro D hD
  rw [show (fun x => v (j x) x) ⁻¹' D = ⋃ n, {x | j x = n} ∩ (v n ⁻¹' D) by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨j x,rfl,hx⟩
    · intro hx
      obtain ⟨n,hn,hnD⟩ := mem_iUnion.mp hx
      change j x = n at hn
      change v (j x) x ∈ D
      rw [hn]
      exact hnD]
  exact MeasurableSet.iUnion fun n =>
    (hj (measurableSet_singleton n)).inter (hv n hD)

theorem measurable_evalRows {P : Type*} [MeasurableSpace P] {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] {e : ∀ i, ℕ → X i → X i}
    (he : ∀ i j, Measurable (e i j)) {h : P → ∀ i, X i} (hh : Measurable h) :
    Measurable (fun v : P × (ℕ → ℕ) => evalRows e (h v.1) v.2) :=
  measurable_pi_iff.mpr fun i => measurable_varyingIndex
    (fun j => (he i j).comp ((measurable_pi_apply i).comp (hh.comp measurable_fst)))
    ((measurable_pi_apply i).comp measurable_snd)

noncomputable def traceBit (f : (ℕ → ℕ) → JPCube.Cantor) (k : ℕ) {n : ℕ}
    (t : Indices n) : Bool := by
  classical
  exact if trace f k t then true else false

@[simp] theorem traceBit_true (f : (ℕ → ℕ) → JPCube.Cantor) (k : ℕ) {n : ℕ}
    (t : Indices n) : traceBit f k t = true ↔ trace f k t := by
  classical
  by_cases h : trace f k t <;> simp [traceBit,h]

theorem measurable_traceBit
    {P : Type*} [MeasurableSpace P] [StandardBorelSpace P]
    {f : P × (ℕ → ℕ) → JPCube.Cantor} (hf : Measurable f)
    (k : ℕ) {n : ℕ} (t : Indices n) :
    Measurable (fun x => traceBit (fun z => f (x,z)) k t) := by
  classical
  letI := upgradeStandardBorel P
  let D : Set (P × (ℕ → ℕ)) := {v | f v k = true}
  have hD : MeasurableSet D :=
    ((measurable_pi_apply k).comp hf) (measurableSet_singleton true)
  have ht : MeasurableSet (traceParameters D t) := measurableSet_traceParameters hD n t
  change Measurable (fun x : P => if x ∈ traceParameters D t then true else false)
  exact Measurable.ite ht measurable_const measurable_const

end InvariantsUniversality.ChartTable

end

