import RCPull
open Set Function Filter MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.GregoryFragment (ValueList EnumerationTest)
open InvariantsUniversality.HomogeneousHost
open EastonGround
noncomputable section
namespace InvariantsUniversality.RandomCollapse10B1
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.Transport.Transfer (exists_unconditional_uniform_iso)
open InvariantsUniversality.Chapter8.ClassHitTests (fairHaar_atomless)
open InvariantsUniversality.Chapter8.DiagonalEvaluation (measure_prefix_read_pieces prefix_read_single_oracle)
open InvariantsAndUniversality.MeasureExtensions (EventTrace)

theorem fair_chart (μ : Measure Cantor) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ F G : Cantor → Cantor, MeasurePreserving F μ fairHaar ∧ MeasurePreserving G fairHaar μ ∧
      (∀ᵐ r ∂μ, G (F r) = r) ∧ ∀ᵐ t ∂fairHaar, F (G t) = t := by
  have : NullSingletonClass fairHaar := fairHaar_atomless
  obtain ⟨u,q,mu,mq,qu,uq⟩ := exists_unconditional_uniform_iso μ
  obtain ⟨v,s,mv,ms,sv,vs⟩ := exists_unconditional_uniform_iso fairHaar
  refine ⟨s ∘ u,q ∘ v,ms.comp mu,mq.comp mv,?_,?_⟩
  · filter_upwards [mu.quasiMeasurePreserving.ae vs,qu] with r h k
    change v (s (u r)) = u r at h
    exact (congrArg q h).trans k
  · filter_upwards [mv.quasiMeasurePreserving.ae uq,sv] with r h k
    change u (q (v r)) = v r at h
    exact (congrArg s h).trans k

theorem fair_iso (μ : Measure Cantor) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Nonempty (EventMeasureAlgebra μ ≃o EventMeasureAlgebra fairHaar) := by
  obtain ⟨F,G,hF,hG,h,_⟩ := fair_chart μ
  have t : EventTrace F μ := by
    intro A m
    refine ⟨G ⁻¹' A,m.preimage ?_,?_⟩
    · exact hG.measurable
    · filter_upwards [h] with r e
      exact (congrArg (fun x => x ∈ A) e).symm
  have E := measureAlgebraIso_of_eventTrace hF.measurable μ t
  rw [hF.map_eq] at E
  exact ⟨E.symm⟩

theorem random_algebra (z : TapeName) (μ : Measure Cantor) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hr : randomBoolean μ z = ⊤) :
    Atomless (generated z) ∧ RandomAlgebra (generated z) := by
  obtain ⟨ν,p,n,faith⟩ := faithful_law z μ hr
  obtain ⟨E,_⟩ := faithful_iso z ν faith
  obtain ⟨I⟩ := fair_iso ν
  exact ⟨(atomless_iff z).mpr (fun r => (faith _ (measurableSet_singleton r)).mp
    (measure_singleton r)),generated_closed z,⟨E.symm.trans I⟩⟩

theorem one_code (μ : Measure Cantor) [IsProbabilityMeasure μ] (F : Cantor → Cantor)
    (m : Measurable F) :
    ∃ p, ∀ᵐ t ∂μ, physicalTapeReducesTo (F t) (physicalInterleaveTape p t) := by
  obtain ⟨D,hd,full⟩ := measure_prefix_read_pieces μ F m
  obtain ⟨c,hc⟩ := prefix_read_single_oracle F D (fun i => (hd i).2)
  exact ⟨c,full.mono hc⟩

theorem raise_code {q p a b : Cantor} (hp : physicalTapeReducesTo q p)
    (h : physicalTapeReducesTo a (physicalInterleaveTape q b)) :
    physicalTapeReducesTo (physicalInterleaveTape p a) (physicalInterleaveTape p b) :=
  physicalInterleaveTape_least (physicalInterleaveTape_left_reduces _ _)
    (physicalTapeReducesTo_trans h (physicalInterleaveTape_least
      (physicalTapeReducesTo_trans hp (physicalInterleaveTape_left_reduces _ _))
      (physicalInterleaveTape_right_reduces _ _)))

theorem chart_code (μ : Measure Cantor) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ (p : Cantor) (F : Cantor → Cantor), MeasurePreserving F μ fairHaar ∧
      ∀ᵐ r ∂μ, actualTapeDegreeSame (physicalInterleaveTape p r)
        (physicalInterleaveTape p (F r)) := by
  obtain ⟨F,G,mf,mg,h,_⟩ := fair_chart μ
  obtain ⟨c,hc⟩ := one_code μ F mf.measurable
  obtain ⟨d,hd⟩ := one_code fairHaar G mg.measurable
  refine ⟨physicalInterleaveTape c d,F,mf,?_⟩
  filter_upwards [h,hc,mf.quasiMeasurePreserving.ae hd] with r he h₁ h₂
  change physicalTapeReducesTo (G (F r)) (physicalInterleaveTape d (F r)) at h₂
  rw [he] at h₂
  exact ⟨raise_code (physicalInterleaveTape_right_reduces c d) h₂,
    raise_code (physicalInterleaveTape_left_reduces c d) h₁⟩

theorem join_meas (p : Cantor) : Measurable (physicalInterleaveTape p) :=
  InvariantsUniversality.SmoothFiber9416.physicalInterleaveTape_measurable_for_game.comp
    (measurable_const.prodMk measurable_id)

theorem name_comp (z : TapeName) {f g : Cantor → Cantor} (mf : Measurable f) (mg : Measurable g) :
    applyName (g ∘ f) z = applyName g (applyName f z) :=
  funext fun i => ev_map z mf ((bit_meas i).preimage mg)

def translated (z : TapeName) : Prop :=
  ∃ p : Cantor, (⨆ w : TapeName,
    degreeSameBoolean (joinName p z) (joinName p w) ⊓ randomBoolean fairHaar w) = ⊤

theorem translation_of_random (z : TapeName) (ha : Atomless (generated z))
    (hr : RandomAlgebra (generated z)) : translated z := by
  obtain ⟨E⟩ := hr.2
  obtain ⟨μ,pμ,dμ,hμ⟩ := pull_law E.symm ha
  obtain ⟨p,F,mf,h⟩ := chart_code μ
  have r : randomBoolean fairHaar (applyName F z) = ⊤ := by
    have q := random_map z μ mf.measurable
    rw [hμ,mf.map_eq] at q
    exact top_unique q
  have d : degreeSameBoolean (joinName p z) (joinName p (applyName F z)) = ⊤ := by
    have m := join_meas p
    have mg := m.comp mf.measurable
    unfold degreeSameBoolean joinName
    rw [← name_comp z mf.measurable m,← ev_map_pair z m mg actualTapeDegreeSame_borel]
    exact ev_ae z μ hμ (actualTapeDegreeSame_borel.preimage (m.prodMk mg)) h
  refine ⟨p,top_unique (le_iSup_of_le (applyName F z) ?_)⟩
  exact le_inf d.ge r.ge
end InvariantsUniversality.RandomCollapse10B1
