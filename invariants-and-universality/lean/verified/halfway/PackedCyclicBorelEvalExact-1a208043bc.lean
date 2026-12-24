module
public import CoordinateLiteralPrimeBasisExact
public import JointGroupsMultiCyclicExact
public import LevelDivisionBorelFiniteSumExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical DirectSum BigOperators LevelDivision.Code
open Function Set MeasureTheory
open Coordinates LevelDivision LevelDivision.Code IU.Root.Ch17.JointGroups
noncomputable section

theorem packedMulticyclic_eval {r : ℕ} {I : Fin r → Type} {D : Type} [AddCommGroup D]
    (o : ∀ i, I i → ℕ) (b : (∀ i, I i) → D)
    (f : MultilinearMap ℤ (MultiCyclicAxes o) D)
    (hf : ∀ i, f (multicyclicGenerator o i) = b i)
    (p : ∀ i, Raw (I i) ℤ) :
    f (fun i => cyclicPack (o i) (pack (p i))) = ∑ j : (∀ i, Fin (p i).1),
      (∏ i, ((p i).2 (j i)).2) • b (fun i => ((p i).2 (j i)).1) := by
  simp only [pack,map_sum]
  rw [f.map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h (i : Fin r) : cyclicPack (o i) (Finsupp.single ((p i).2 (j i)).1 ((p i).2 (j i)).2) =
      ((p i).2 (j i)).2 • cyclicGenerator (o i) ((p i).2 (j i)).1 :=
    assemble_single _ _ _
  simp_rw [h]
  exact (f.map_smul_univ _ _).trans (congrArg _ (hf _))

theorem packedMulticyclic_eval_measurable {r : ℕ} {I : Fin r → Type} {D : Type} [AddCommGroup D]
    [∀ i, MeasurableSpace (I i)] [MeasurableSpace D]
    (o : ∀ i, I i → ℕ) (b : (∀ i, I i) → D)
    (f : MultilinearMap ℤ (MultiCyclicAxes o) D)
    (hf : ∀ i, f (multicyclicGenerator o i) = b i) (hb : Measurable b)
    (ha : Measurable (fun z : D×D => z.1+z.2)) (hs : Measurable (fun z : ℤ×D => z.1 • z.2)) :
    Measurable (fun p : ∀ i, Raw (I i) ℤ => f (fun i => cyclicPack (o i) (pack (p i)))) := by
  let R := ∀ i, Raw (I i) ℤ
  let c (p : R) (i : Fin r) := (p i).1
  have hc : Measurable c := Measurable.of_eval (fun i => (measurable_pi_apply i).fst)
  let G (a : Fin r → ℕ) (p : R) : D := ∑ j : (∀ i, Fin (a i)),
      (∏ i, ((p i).2 (j i)).2) • b (fun i => ((p i).2 (j i)).1)
  have hG (a : Fin r → ℕ) : Measurable (G a) := by
    let term (j : ∀ i, Fin (a i)) (p : R) : D :=
      (∏ i, ((p i).2 (j i)).2) • b (fun i => ((p i).2 (j i)).1)
    have ht (j : ∀ i, Fin (a i)) : Measurable (term j) := by
      have h (i : Fin r) : Measurable (fun p : R => (p i).2 (j i).val) :=
        (rawEntry_measurable _).comp (measurable_pi_apply i)
      have hm : Measurable (fun p : R => ∏ i, ((p i).2 (j i)).2) :=
        measurable_countable_finset_prod Finset.univ _ (fun i _ => (h i).snd)
      have hlabels : Measurable (fun p : R => fun i => ((p i).2 (j i)).1) :=
        Measurable.of_eval (fun i => (h i).fst)
      exact hs.comp (hm.prodMk (hb.comp hlabels))
    have hsum (s : Finset (∀ i, Fin (a i))) : Measurable (fun p => ∑ j ∈ s, term j p) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact measurable_const
      | insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        exact ha.comp ((ht j).prodMk ih)
    exact hsum Finset.univ
  simp_rw [packedMulticyclic_eval o b f hf]
  exact measurable_countable_cases c hc G hG

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.packedMulticyclic_eval_measurable
