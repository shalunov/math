module
public import MixedCyclicAxesExact
public import FixedBorelCyclicGeneratorExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators LevelDivision.Code LevelDivision Cardinal
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section

theorem fixed_two_torsion_completion {K D : Type} [AddCommGroup D] [MeasurableSpace D]
    [StandardBorelSpace D] (hk : ℵ₀ ≤ #K) (hkc : #K ≤ Cardinal.continuum) (hK : Kunen K)
    (ha : Measurable (fun z : D×D => z.1+z.2))
    (hs : Measurable (fun z : ℤ×D => z.1 • z.2))
    {n : ℕ} (β : Fin (n+1) → Bool) {s t : Fin (n+1)}
    (hst : s ≠ t) (hβs : β s = true) (hβt : β t = true) :
    ∃ (f : MultilinearMap ℤ (MultiCyclicAxes (fun i => axisLabelOrder (β i))) D)
      (g : MultilinearMap ℤ (fun i => AxisHost (β i)) D),
      Measurable g ∧
      (∀ x m, 0 < m → (∀ i, (actualAxisRecords (β i)).order (x i) ∣ m) →
        g x = f (fun i => (actualAxisRecords (β i)).trunc m (x i))) ∧
      (∀ (X : Fin (n+1) → Type), (∀ i, #(X i) ≤ #K) →
        ∀ u : ((i : Fin (n+1)) → X i) → D,
        ∀ tags : ∀ i, X i → AxisTag (β i),
          (∀ x i, axisTagOrder (β i) (tags i (x i)) • u x = 0) →
          ∃ p : ∀ i, X i ↪ Cantor,
            ∀ x, f (multicyclicGenerator (fun i => axisLabelOrder (β i))
              (fun i => axisLabelPack (β i) (tags i (x i),p i (x i)))) = u x) := by
  let Tag (i : Fin (n+1)) := AxisTag (β i)
  let L (i : Fin (n+1)) := AxisLabels (β i)
  let O (i : Fin (n+1)) := axisLabelOrder (β i)
  obtain ⟨c,hc,hann,hU⟩ := clipped_cyclic_palette hk hkc hK n Tag
    (fun i => axisTagOrder (β i)) (fun i => axisTagOrder_measurable (β i)) ha
  let c' (x : ∀ i, L i) := c (fun i => axisLabelRead (β i) (x i))
  have hc' : Measurable c' :=
    hc.comp (Measurable.of_eval fun i => (axisLabelRead_measurable (β i)).comp (measurable_pi_apply i))
  have hcl (x : ∀ i, L i) (i : Fin (n+1)) : (O i (x i) : ℤ) • c' x = 0 := by
    change (axisLabelOrder (β i) (x i) : ℤ) • c' x = 0
    rw [natCast_zsmul,← axisLabelOrder_read (β i) (x i)]
    exact hann (fun i => axisLabelRead (β i) (x i)) i
  obtain ⟨f,hf⟩ := finite_multicyclic_extend (n+1) L O c' hcl
  have hfm := packedMulticyclic_eval_measurable O c' f hf hc' ha hs
  have hw (i : Fin (n+1)) (h : β i=true) : (actualAxisRecords (β i)).TorsionWitness := by
    rw [h]
    exact actualAxisRecords_torsion
  obtain ⟨g,hgm,hg⟩ := exact_modular_cyclic_receiver hst (fun i => actualAxisRecords (β i))
    (hw s hβs) (hw t hβt) f hfm
  refine ⟨f,g,hgm,hg,?_⟩
  intro X hX u tags htags
  obtain ⟨p,hp⟩ := hU X hX u tags htags
  refine ⟨p,fun x => ?_⟩
  rw [hf]
  change c (fun i => axisLabelRead (β i) (axisLabelPack (β i) (tags i (x i),p i (x i)))) = _
  simpa only [axisLabelRead_pack] using hp x

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.fixed_two_torsion_completion
