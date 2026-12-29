import RR.Independent
import Mathlib.Probability.ProductMeasure
open MeasureTheory Set
open scoped ENNReal Classical
open RR.Transport
namespace RR.Trials
noncomputable section
variable {I : Type} {m : ℕ}

def coin (m : ℕ) : Measure (Fin m) := (m : ℝ≥0∞)⁻¹ • Measure.count

instance [NeZero m] : IsProbabilityMeasure (coin m) := by
  constructor
  rw [coin,Measure.smul_apply,smul_eq_mul]
  have e : Measure.count (Set.univ : Set (Fin m)) = (m:ℝ≥0∞) := by
    simp [Measure.count_apply]
  rw [e,ENNReal.inv_mul_cancel (by simp [NeZero.ne m]) (by simp)]

def noise (J : Type) (m : ℕ) := Measure.infinitePi (fun _ : J => coin m)

abbrev Ω (I : Type) (m : ℕ) := List (Option I) → Fin m
abbrev draws (I : Type) (m : ℕ) := noise (List (Option I)) m
instance prob_noise (J : Type) (m : ℕ) [NeZero m] : IsProbabilityMeasure (noise J m) := by
  unfold noise
  infer_instance

variable [NeZero m]

/-- Generalization of the book's fair_map_injective from bits to Fin m. -/
theorem restrict_noise {J K : Type} (e : J → K) (h : Function.Injective e) :
    MeasurePreserving (fun x i => x (e i)) (noise K m) (noise J m) := by
  refine ⟨Measurable.of_eval fun i => measurable_pi_apply (e i),?_⟩
  let p := Equiv.ofInjective e h
  let q := MeasurableEquiv.piCongrLeft (fun _ : J => Fin m) p.symm
  have t : (fun (x : K → Fin m) i => x (e i)) = q ∘ (Set.range e).domRestrict := by
    funext x i
    change x (e i) = (Equiv.piCongrLeft (fun _ : J => Fin m) p.symm) ((Set.range e).domRestrict x) i
    rw [Equiv.piCongrLeft_apply_eq_cast]
    rfl
  rw [t,← Measure.map_map q.measurable (measurable_pi_iff.2 fun i => measurable_pi_apply i.1)]
  unfold noise
  rw [Measure.infinitePi_map_restrict']
  exact Measure.infinitePi_map_piCongrLeft (fun _ : J => coin m) p.symm

def root (x : Ω I m) := x [none]
def child (x : Ω I m) (i : I) : Ω I m := fun w => x (some i :: w)

omit [NeZero m] in
theorem child_meas (i : I) : Measurable (fun x : Ω I m => child x i) :=
  Measurable.of_eval fun w => measurable_pi_apply (some i :: w)

variable [Fintype I]

theorem split_trials :
    MeasurePreserving (fun x : Ω I m => (child x,root x)) (draws I m)
      ((Measure.pi (fun _ : I => draws I m)).prod (coin m)) := by
  let e : Option I × List (Option I) → List (Option I) := fun z => z.1 :: z.2
  have h : Function.Injective e := by
    rintro ⟨i,w⟩ ⟨j,v⟩ u
    simpa [e] using u
  have a := restrict_noise (m:=m) e h
  have u : MeasurePreserving (MeasurableEquiv.curry (Option I) (List (Option I)) (Fin m))
      (noise (Option I × List (Option I)) m) (Measure.pi (fun _ : Option I => draws I m)) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable,?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry (fun (_ : Option I) (_ : List (Option I)) => coin m)
  let g := MeasurableEquiv.piOptionEquivProd (fun _ : Option I => Ω I m)
  have y : MeasurePreserving g.symm
      ((Measure.pi (fun _ : I => draws I m)).prod (draws I m))
      (Measure.pi fun _ : Option I => draws I m) :=
    ⟨g.symm.measurable,Measure.pi_map_piOptionEquivProd (fun _ : Option I => draws I m)⟩
  have j : MeasurePreserving (Function.eval ([] : List (Option I))) (draws I m) (coin m) :=
    measurePreserving_eval_infinitePi (fun _ => coin m) _
  exact ((MeasurePreserving.id _).prod j).comp ((MeasurePreserving.symm g.symm y).comp (u.comp a))

def sample (F : I → Record → Record) (Y : I → Ω I m → Record) (x : Ω I m) :=
  outcome F m (root x).val (fun i => Y i (child x i))

def play (F : I → Record → Record) (p : (I → Record) × Fin m) := outcome F m p.2.val p.1

omit [NeZero m] in
theorem play_meas {F : I → Record → Record} (f : ∀ i, Enum.Operator (F i)) :
    Measurable (play (m:=m) F) := by
  have s (j : Fin m) : Measurable (fun p : (I → Record) × Fin m => outcome F m j.val p.1) :=
    (outcome_meas f _ _).comp measurable_fst
  intro U h
  have e : play (m:=m) F ⁻¹' U = ⋃ j : Fin m,
      {p : (I → Record) × Fin m | p.2 = j} ∩ {p | outcome F m j.val p.1 ∈ U} := by
    ext ⟨x,j⟩
    simp [play]
  rw [e]
  exact MeasurableSet.iUnion fun j =>
    ((measurableSet_singleton j).preimage measurable_snd).inter (h.preimage (s j))

theorem inputs {Y : I → Ω I m → Record} (y : ∀ i, Measurable (Y i)) :
    MeasurePreserving (fun x => (fun i => Y i (child x i),root x)) (draws I m)
      ((Measure.pi (fun i => (draws I m).map (Y i))).prod (coin m)) := by
  have q : MeasurePreserving (fun x : I → Ω I m => fun i => Y i (x i))
      (Measure.pi (fun _ : I => draws I m)) (Measure.pi (fun i => (draws I m).map (Y i))) :=
    ⟨Measurable.of_eval fun i => (y i).comp (measurable_pi_apply i),
      Measure.pi_map_pi (fun i => (y i).aemeasurable)⟩
  exact (q.prod (MeasurePreserving.id _)).comp split_trials

theorem sample_meas {F : I → Record → Record} (f : ∀ i, Enum.Operator (F i))
    {Y : I → Ω I m → Record} (y : ∀ i, Measurable (Y i)) :
    Measurable (sample F Y) :=
  (play_meas f).comp (inputs y).measurable

theorem sample_mass {F : I → Record → Record} (f : ∀ i, Enum.Operator (F i))
    {Y : I → Ω I m → Record} (y : ∀ i, Measurable (Y i))
    {U : Set Record} (p : MeasurableSet U) :
    (draws I m).real (sample F Y ⁻¹' U) =
      probability F m (fun i => (draws I m).map (Y i)) U := by
  let μ := Measure.pi (fun i => (draws I m).map (Y i))
  have v := p.preimage (play_meas (m:=m) f)
  have r := (inputs y).measureReal_preimage v.nullMeasurableSet
  have a : MeasurePreserving Prod.swap (μ.prod (coin m)) ((coin m).prod μ) :=
    ⟨measurable_swap,Measure.prod_swap⟩
  let E := Prod.swap ⁻¹' (play (m:=m) F ⁻¹' U)
  have e : (μ.prod (coin m)).real (play (m:=m) F ⁻¹' U) = ((coin m).prod μ).real E := by
    rw [← a.measureReal_preimage (v.preimage measurable_swap).nullMeasurableSet]
    simp [Set.preimage_preimage]
  refine r.trans (e.trans ?_)
  rw [measure_slice _ _ (v.preimage measurable_swap)]
  unfold coin
  rw [integral_smul_measure,integral_count,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,
    inv_mul_eq_div]
  exact congrArg (fun z : ℝ => z / m)
    (Fin.sum_univ_eq_sum_range (fun j => μ.real (outcome F m j ⁻¹' U)) m)
end
end RR.Trials
