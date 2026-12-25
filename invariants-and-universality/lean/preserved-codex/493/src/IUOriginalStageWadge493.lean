import IU743RecursiveStages
import IUPrimeChainWadgeOuter493

/-! The Wadge clause of prime.tex, jp:jump, for the original recursive stages. -/

open Set InvariantsUniversality.PrimeChain

namespace InvariantsUniversality.PrimeExtension

/-- The zero section along the replicated rows reads the outer ideal of this stage. -/
theorem PrimeStageData.graph_not_primePi (s : PrimeStageData) :
    ¬ PrimePi s.rank.val {p : Cantor × Cantor | s.ideal.Rel p.1 p.2} := by
  intro h
  apply s.outer s.I s.ip Subset.rfl
  let f : Cantor → Cantor × Cantor := fun x => (replicateOuter x, fun _ => false)
  have hf : Continuous f := continuous_replicateOuter.prodMk continuous_const
  have e : s.I.codes = f ⁻¹' {p : Cantor × Cantor | s.ideal.Rel p.1 p.2} :=
    Set.ext fun x => (primeCompose_replicateOuter_zero (I := s.I) s.jp x).symm
  rw [e]
  exact h.preimage hf

/-- The chosen rank is at least the successor of the stage. This leaves room
for the step from additive rank η to multiplicative rank η + 1. -/
theorem originalStage_graph_exclusions (i : CountableRank) {η : Ordinal.{0}}
    (hη : 1 ≤ η) (hi : η < i.val + 1) :
    let G := {p : (ℕ → Bool) × (ℕ → Bool) | (originalStage i).ideal.Rel p.1 p.2}
    ¬ PrimePi η G ∧ ¬ PrimeSigma η G := by
  intro G
  have bound : i.val + 1 ≤ (originalStage i).rank.val :=
    (actualPrimeStage_spec (Classical.choice exists_primeEquivalenceCodeBank) i).1
  have lt := hi.trans_le bound
  have high : ¬ PrimePi (originalStage i).rank.val G := (originalStage i).graph_not_primePi
  refine ⟨fun h => high (h.mono lt.le), fun h => ?_⟩
  have step : PrimePi (Order.succ η) G := PrimeSigma.complement_succ hη h
  exact high (step.mono (Order.succ_le_of_lt lt))

/-- The comparison argument has exactly the type of BorelWadge.comparison. -/
theorem originalStage_strictWadge
    (comparison : ∀ {A : Set (ℕ → ℕ)} {G : Set ((ℕ → Bool) × (ℕ → Bool))},
      MeasurableSet A → MeasurableSet G →
        (∃ f, Continuous f ∧ A = f ⁻¹' G) ∨ (∃ g, Continuous g ∧ Gᶜ = g ⁻¹' A))
    (i : CountableRank) {η : Ordinal.{0}} (hη : 1 ≤ η) (hi : η < i.val + 1)
    {A : Set (ℕ → ℕ)} (hA : PrimePi η A) :
    let G := {p : (ℕ → Bool) × (ℕ → Bool) | (originalStage i).ideal.Rel p.1 p.2}
    (∃ f : (ℕ → ℕ) → (ℕ → Bool) × (ℕ → Bool), Continuous f ∧ A = f ⁻¹' G) ∧
    ¬ ∃ g : (ℕ → Bool) × (ℕ → Bool) → (ℕ → ℕ), Continuous g ∧ G = g ⁻¹' A := by
  intro G
  have mG : MeasurableSet G := (originalStage i).ideal.diff_code_borel (originalStage i).borel
  have low : ¬ PrimePi η G ∧ ¬ PrimeSigma η G := originalStage_graph_exclusions i hη hi
  refine ⟨(comparison hA.measurableSet mG).resolve_right ?_, ?_⟩
  · rintro ⟨g, hg, e⟩
    have hc : PrimePi η Gᶜ := by
      rw [e]
      exact hA.preimage hg
    apply low.2
    simpa only [PrimePi, compl_compl] using hc
  · rintro ⟨g, hg, e⟩
    apply low.1
    rw [e]
    exact hA.preimage hg

end InvariantsUniversality.PrimeExtension
