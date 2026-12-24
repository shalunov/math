import IUEndJointArrowCore1871
import IUEndUniversalPhysicalScores

universe v f g
namespace InvariantsUniversality.Chapter18
open Set Function Ordinal Order MeasureTheory
open Chapter4 Chapter4.Interval Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1950000

variable {X : Type f} [MeasurableSpace X] {Z : Type g} [MeasurableSpace Z]
variable {E : Setoid X} {F : Setoid Z} {p : ℕ} {c : JointColorPair E.r→Fin p}
variable (W : JointArrowWitness E F p c) {J : Type v} (K : J→Setoid X) (U : Set J)

def JointArrowWitness.TranslationScores (e : X→FairTape) (Q : ℝ≥0∞→Prop) : Prop :=
  ∀ i∈U,∃ q∈EndExactFairCouplings,∀ z,Q (q (endMenuHaarEvent (K i) e (W.run z)))

theorem jointArrow_fixed_translation_scores_iff [Nonempty Z] (e : X→FairTape)
    (he : MeasurableEmbedding e)
    (mK : ∀ i,MeasurableSet {q : X×X | (K i).r q.1 q.2}) :
    W.InClass K U ↔ W.TranslationScores K U e (fun t=>1/2<t) := by
  constructor
  · rintro ⟨x,hx⟩ i hi
    refine ⟨endMenuHaarLaw (e x),endMenuHaarLaw_marginals (e x),fun z=>?_⟩
    rw [endMenuHaarLaw_optimal (K i) e he (mK i) _ _ ((K i).symm (hx z i hi))]
    norm_num
  · intro h
    let z₀ : Z := Classical.choice ‹Nonempty Z›
    refine ⟨W.run z₀,fun z i hi=>?_⟩
    by_contra hne
    obtain ⟨q,hq,hval⟩ := h i hi
    let R (z : Z) := endMenuHaarEvent (K i) e (W.run z)
    have disj := endMenuHaarEvent_disjoint (K i) e he.injective hne
    have mR := endMenuHaarEvent_measurable (K i) e he (mK i) (W.run z)
    have qone : q Set.univ=1 := by rw [← Measure.fst_univ,hq.1,measure_univ]
    have hupper : q (R z₀) + q (R z) ≤ 1 := by
      rw [← measure_union disj mR,←qone]
      exact measure_mono (subset_univ _)
    have hLower : (1/2:ℝ≥0∞)+(1/2:ℝ≥0∞)<q (R z₀)+q (R z) :=
      ENNReal.add_lt_add (hval z₀) (hval z)
    rw [ENNReal.add_halves] at hLower
    exact hLower.not_ge hupper

end
end InvariantsUniversality.Chapter18
#print axioms InvariantsUniversality.Chapter18.jointArrow_fixed_translation_scores_iff
