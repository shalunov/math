import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Dirac.Def

open Set MeasureTheory
open scoped ENNReal
/-!
# Two local reductions for §13.B.1

Lines 3401, 3404, 3407 of Geometry-of-Measure-Extensions.tex.
A Markov kernel is written out as a family of Borel measures of mass one,
measurable on each Borel event. The outputs use Borelness of the *particular*
recoded relation, the missing intermediate conclusion of the forcing proof.
-/

namespace IU13B.Khezeli

abbrev C := ℕ → Bool

/-- Fixed Borel recoding of the usual real line by Cantor space. -/
noncomputable def code : ℝ ≃ᵐ C := by
  apply Nonempty.some
  have p : Perfect (univ : Set ℝ) := by
    refine ⟨isClosed_univ, preperfect_iff_nhds.mpr ?_⟩
    intro x _ U hU
    obtain ⟨y, hy, hne⟩ := mem_closure_iff_nhds.mp (dense_compl_singleton x x) U hU
    exact ⟨y, ⟨hy, mem_univ _⟩, hne⟩
  obtain ⟨g, _, hm, hi⟩ := p.exists_nat_bool_injection univ_nonempty
  obtain ⟨f, fm, fi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated ℝ
  exact ⟨PolishSpace.borelSchroederBernstein fm fi hm.measurable hi⟩

def recode (A : Set (ℝ × ℝ)) : Set (C × C) :=
  {p | (code.symm p.1, code.symm p.2) ∈ A}

theorem of_recode (A : Set (ℝ × ℝ)) (h : MeasurableSet (recode A)) : MeasurableSet A := by
  have m := (code.measurable.comp measurable_fst).prodMk (code.measurable.comp measurable_snd)
  simpa [preimage, recode, Function.comp_def] using m h

theorem recode_inputs (A : Set (ℝ × ℝ))
    (hs : ∀ x : ℝ, MeasurableSet {y | (x, y) ∈ A})
    (ht : ∀ f : ℝ → ℝ, Measurable f → MeasurableSet {x | (x, f x) ∈ A}) :
    (∀ x : C, MeasurableSet {y | (x, y) ∈ recode A}) ∧
    (∀ g : C → C, Continuous g → MeasurableSet {x | (x, g x) ∈ recode A}) := by
  refine ⟨fun x => code.symm.measurable (hs (code.symm x)), ?_⟩
  intro g hg
  have h := ht (fun x => code.symm (g (code x)))
    (code.symm.measurable.comp (hg.measurable.comp code.measurable))
  simpa [preimage, recode] using code.symm.measurable h

/-- Dirac kernels convert evaluations into all Borel graph tests. -/
theorem kernel_graph_test (A : Set (ℝ × ℝ))
    (hs : ∀ x : ℝ, MeasurableSet {y | (x, y) ∈ A})
    (h : ∀ μ : ℝ → Measure ℝ, (∀ x, μ x univ = 1) →
      (∀ S : Set ℝ, MeasurableSet S → Measurable fun x => μ x S) →
      Measurable fun x => μ x {y | (x, y) ∈ A})
    (g : ℝ → ℝ) (hg : Measurable g) :
    MeasurableSet {x | (x, g x) ∈ A} := by
  let μ := fun x => Measure.dirac (g x)
  have m : ∀ S : Set ℝ, MeasurableSet S → Measurable fun x => μ x S := by
    intro S hS
    convert (show Measurable (fun x => S.indicator (1 : ℝ → ℝ≥0∞) (g x)) from
      (measurable_const.indicator hS).comp hg) using 1
    funext x
    exact (Measure.dirac_apply' (g x) hS)
  have d := h μ (fun _ => Measure.dirac_apply_of_mem (mem_univ _)) m
  convert d (measurableSet_singleton (1 : ℝ≥0∞)) using 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, μ, Measure.dirac_apply' _ (hs x)]
  by_cases e : (x, g x) ∈ A <;> simp [indicator, e]

theorem of_measurable_graph (f : ℝ → ℝ) (h : MeasurableSet {p : ℝ × ℝ | f p.1 = p.2}) :
    Measurable f := by
  intro s hs
  let D := {p : ℝ × ℝ | f p.1 = p.2} ∩ Prod.snd ⁻¹' s
  have hi : InjOn Prod.fst D := by
    intro x hx y hy he
    exact Prod.ext he (hx.1.symm.trans ((congrArg f he).trans hy.1))
  have hm := (h.inter (measurable_snd hs)).image_of_measurable_injOn measurable_fst hi
  have eq : f ⁻¹' s = Prod.fst '' D := by
    ext x
    constructor
    · exact fun hx => ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hs'⟩, rfl⟩
      change f p.1 ∈ s
      rw [hp]
      exact hs'
  exact eq.symm ▸ hm

theorem kernel_inputs (A : Set (ℝ × ℝ))
    (hs : ∀ x : ℝ, MeasurableSet {y | (x, y) ∈ A})
    (h : ∀ μ : ℝ → Measure ℝ, (∀ x, μ x univ = 1) →
      (∀ S : Set ℝ, MeasurableSet S → Measurable fun x => μ x S) →
      Measurable fun x => μ x {y | (x, y) ∈ A}) :
    (∀ x : C, MeasurableSet {y | (x, y) ∈ recode A}) ∧
    (∀ g : C → C, Continuous g → MeasurableSet {x | (x, g x) ∈ recode A}) :=
  recode_inputs A hs (kernel_graph_test A hs h)

theorem total_inputs (f : ℝ → ℝ)
    (h : ∀ g : ℝ → ℝ, Measurable g → MeasurableSet {x | f x = g x}) :
    (∀ x : C, MeasurableSet {y | (x, y) ∈ recode {p | f p.1 = p.2}}) ∧
    (∀ g : C → C, Continuous g →
      MeasurableSet {x | (x, g x) ∈ recode {p | f p.1 = p.2}}) := by
  refine recode_inputs _ ?_ h
  intro x
  simp [eq_comm]

theorem total_of_recode (f : ℝ → ℝ)
    (h : MeasurableSet (recode {p | f p.1 = p.2})) : Measurable f :=
  of_measurable_graph f (of_recode _ h)

/-- A counterexample to either assertion yields an explicit Cantor test
counterexample, by recoding the relation or the total graph. -/
theorem counterexample_transfer
    (bad : (∃ A : Set (ℝ × ℝ), (∀ x : ℝ, MeasurableSet {y | (x, y) ∈ A}) ∧
      (∀ μ : ℝ → Measure ℝ, (∀ x, μ x univ = 1) →
        (∀ S : Set ℝ, MeasurableSet S → Measurable fun x => μ x S) →
        Measurable fun x => μ x {y | (x, y) ∈ A}) ∧ ¬ MeasurableSet A) ∨
      (∃ f : ℝ → ℝ, (∀ g : ℝ → ℝ, Measurable g → MeasurableSet {x | f x = g x}) ∧
        ¬ Measurable f)) :
    ∃ B : Set (C × C), (∀ x : C, MeasurableSet {y | (x, y) ∈ B}) ∧
      (∀ g : C → C, Continuous g → MeasurableSet {x | (x, g x) ∈ B}) ∧ ¬ MeasurableSet B := by
  rcases bad with ⟨A, hs, h, hn⟩ | ⟨f, h, hn⟩
  · obtain ⟨s, t⟩ := kernel_inputs A hs h
    exact ⟨recode A, s, t, fun m => hn (of_recode A m)⟩
  · obtain ⟨s, t⟩ := total_inputs f h
    exact ⟨recode {p | f p.1 = p.2}, s, t, fun m => hn (total_of_recode f m)⟩

end IU13B.Khezeli
