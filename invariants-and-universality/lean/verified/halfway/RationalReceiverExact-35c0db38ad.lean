module
public import RationalBasisTransportExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators LevelDivision.Code LevelDivision Cardinal
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
noncomputable section

theorem quotientPart_torsionFree (A : Type) [AddCommGroup A] :
    TorsionFreeByPositive (A ⧸ torsionPart A) := by
  intro m hm a b e
  change m • a = m • b at e
  apply sub_eq_zero.mp
  exact quotient_torsionfree m hm _ (by rw [smul_sub,e,sub_self])

theorem rationalEnvelope_torsionFree (A : Type) [AddCommGroup A] :
    TorsionFreeByPositive (QEnvelope A) := by
  intro m hm a b e
  have e' : (m : ℚ) • a = (m : ℚ) • b := by
    simpa only [Nat.cast_smul_eq_nsmul] using e
  exact (smul_right_injective _ (Nat.cast_ne_zero.mpr (ne_of_gt hm))) e'

theorem rational_receiver_fixed {C D : Type} [AddCommGroup D] [MeasurableSpace D]
    [StandardBorelSpace D] (hC : ℵ₀ ≤ #C) (hCc : #C ≤ Cardinal.continuum) (hK : Kunen C)
    (hdiv : DivisibleAbelian D) (ha : Measurable (fun z : D×D => z.1+z.2))
    (hs : Measurable (fun z : ℤ×D => z.1 • z.2)) (n : ℕ) :
    ∃ F : MultilinearMap ℤ (fun _ : Fin (n+1) => CantorLex →₀ ℚ) D,
      Measurable F ∧ ∀ (A : Fin (n+1) → Type) [∀ i, AddCommGroup (A i)],
      (∀ i, #(A i) ≤ #C) →
      ∀ f : MultilinearMap ℤ (fun i => A i ⧸ torsionPart (A i)) D,
      ∃ p : ∀ i, (A i ⧸ torsionPart (A i)) →ₗ[ℤ] CantorLex →₀ ℚ,
        ∀ x, F (fun i => p i (x i)) = f x := by
  let P := RationalMultilinearCode D (n+1)
  let : StandardBorelSpace P := rationalMultilinearCode_standardBorel ha hs _
  let : Nonempty P := ⟨(rationalMultilinearCodeEquiv D _).symm 0⟩
  obtain ⟨T,hT,ht⟩ := finite_borel_palette_reader hC hCc hK n P
  let T' (x : Fin (n+1) → CantorLex) := T (fun i => ofLex (x i))
  have hT' : Measurable T' := hT.comp (Measurable.of_eval fun i =>
    (comap_measurable (ofLex : CantorLex → Cantor)).comp (measurable_pi_apply i))
  refine ⟨rationalWordForm T',rationalWordForm_joint_measurable T' hT' ha,?_⟩
  intro A _ hA f
  let iQ (i : Fin (n+1)) := (rationalInclude (A i)).toIntLinearMap
  obtain ⟨g,hg⟩ := extend_multilinear_torsionfree (n+1)
    (fun i => A i ⧸ torsionPart (A i)) (fun i => QEnvelope (A i))
    (fun i => quotientPart_torsionFree (A i)) (fun i => rationalEnvelope_torsionFree (A i))
    hdiv iQ (fun i => rationalInclude_injective (A i)) f
  let I (i : Fin (n+1)) := Module.Free.ChooseBasisIndex ℚ (QEnvelope (A i))
  let b (i : Fin (n+1)) : Module.Basis (I i) ℚ (QEnvelope (A i)) := Module.Free.chooseBasis ℚ _
  have hi (i : Fin (n+1)) : #(I i) ≤ #C :=
    ((Cardinal.mk_le_of_injective (b i).injective).trans (rationalEnvelope_size (A i))).trans
      (max_le (hA i) hC)
  obtain ⟨l,hl⟩ := ht I hi (fun j => rationalCodeOnVectors g (fun i => b i (j i)))
  let e (i : Fin (n+1)) (x : I i) : CantorLex := toLex (l i x)
  refine ⟨fun i => (rationalBasisLabels (b i) (e i)).comp (iQ i),fun x => ?_⟩
  change rationalWordForm T' (fun i => rationalBasisLabels (b i) (e i) (iQ i (x i))) = f x
  rw [rationalBasisLabels_read b e g T' (fun j => hl j),hg]

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.rational_receiver_fixed
