import IUGHCode

/-! Analytic predicates on standard Borel spaces. -/
open Set MeasureTheory GH
namespace IUA11
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def AP (P : X → Prop) : Prop :=
  ∃ D : Set (X × Par), MeasurableSet D ∧ ∀ x, P x ↔ ∃ u, (x,u) ∈ D

namespace AP
variable {P Q : X → Prop}

theorem congr (h : AP P) (he : ∀ x, P x ↔ Q x) : AP Q :=
  (funext fun x => propext (he x) : P = Q) ▸ h

theorem pre (h : AP P) {f : Y → X} (hf : Measurable f) : AP (fun y => P (f y)) := by
  obtain ⟨D,m,e⟩ := h
  exact ⟨_,m.preimage ((hf.comp measurable_fst).prodMk measurable_snd),fun y => e (f y)⟩

theorem meas (h : Measurable P) : AP P :=
  ⟨_,(measurableSet_setOfPred.mpr h).preimage measurable_fst,fun _ =>
    ⟨fun hx => ⟨0,hx⟩,fun ⟨_,hx⟩ => hx⟩⟩

theorem ofSet (h : MeasurableSet {x | P x}) : AP P :=
  meas (measurableSet_setOfPred.mp h)

section
variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

theorem analytic (h : AP P) : AnalyticSet {x | P x} := by
  obtain ⟨D,m,e⟩ := h
  rw [show {x | P x} = Prod.fst '' D by ext x; simp [e]]
  exact m.analyticSet_image measurable_fst

theorem ofAnalytic (h : AnalyticSet {x | P x}) : AP P := by
  rw [AnalyticSet] at h
  rcases h with h|⟨f,hf,e⟩
  · exact ofSet (by rw [h]; exact MeasurableSet.empty)
  refine ⟨_,measurableSet_eq_fun measurable_fst (hf.measurable.comp measurable_snd),?_⟩
  intro x
  change x ∈ {x | P x} ↔ _
  rw [← e]
  exact ⟨fun ⟨u,h⟩ => ⟨u,h.symm⟩,fun ⟨u,h⟩ => ⟨u,Eq.symm h⟩⟩
end

variable [StandardBorelSpace X]

theorem measurable (h : AP P) (k : AP (fun x => ¬ P x)) : MeasurableSet {x | P x} := by
  let := upgradeStandardBorel X
  exact h.analytic.measurableSet_of_compl k.analytic

theorem ex [StandardBorelSpace Y] {P : X → Y → Prop}
    (h : AP (fun p : X × Y => P p.1 p.2)) : AP (fun x => ∃ y, P x y) := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  apply ofAnalytic
  have hm := h.analytic.image_of_continuous continuous_fst
  convert hm using 1
  ext x; simp

theorem all {ι : Type} [Countable ι] {p : ι → X → Prop}
    (h : ∀ i, AP (p i)) : AP (fun x => ∀ i, p i x) := by
  let := upgradeStandardBorel X
  cases isEmpty_or_nonempty ι with
  | inl he => simp only [IsEmpty.forall_iff]; exact meas measurable_const
  | inr he =>
    apply ofAnalytic
    convert AnalyticSet.iInter (fun i => (h i).analytic) using 1
    ext; simp

theorem some {ι : Type} [Countable ι] {p : ι → X → Prop}
    (h : ∀ i, AP (p i)) : AP (fun x => ∃ i, p i x) := by
  let := upgradeStandardBorel X
  apply ofAnalytic
  convert AnalyticSet.iUnion (fun i => (h i).analytic) using 1
  ext; simp

theorem and (h : AP P) (k : AP Q) : AP (fun x => P x ∧ Q x) := by
  have hh (i : Bool) : AP (if i then P else Q) := by cases i; exact k; exact h
  exact (all hh).congr fun x => by simp [and_comm]

theorem or (h : AP P) (k : AP Q) : AP (fun x => P x ∨ Q x) := by
  have hh (i : Bool) : AP (if i then P else Q) := by cases i; exact k; exact h
  exact (some hh).congr fun x => by simp [or_comm]

omit [StandardBorelSpace X] in
theorem evaluation (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    {f : X → Code} (hf : Measurable f) {g : X → Y} (hg : Measurable g) (b : Bool) :
    AP (fun x => Eval Y (f x) (g x) b) := by
  let := upgradeStandardBorel Y
  exact (ofAnalytic (eval_analytic Y b)).pre (hf.prodMk hg)

omit [StandardBorelSpace X] in
theorem invalid {f : X → Code} (hf : Measurable f) : AP (fun x => ¬ Valid (f x)) :=
  (ofAnalytic invalid_analytic).pre hf

theorem sections {f : X → Code} (hf : Measurable f) (hv : ∀ x, Valid (f x))
    {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {g : X → Y} (hg : Measurable g) :
    MeasurableSet {x | g x ∈ read Y (f x)} := by
  exact (evaluation Y hf hg true).measurable
    ((evaluation Y hf hg false).congr fun x => eval_false (hv x))

end AP
end IUA11
