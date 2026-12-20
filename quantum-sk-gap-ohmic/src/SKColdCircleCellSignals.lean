module
public import SKColdSampleCellLimit
public import SKColdActualCircleSamples

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

def circleCellTag (β : ℝ) (m : ℕ) (t : ℝ) : Fin (m+1) :=
  circleDropTerminal m (circleCellIndex β m t)

def circleAliasSignal (β : ℝ) (m : ℕ) (y : PathP) (t : ℝ) : ℝ :=
  signP y (circleCellSite β m (circleCellTag β m t).castSucc)

def circleFullSignal (β : ℝ) (m : ℕ) (y : PathP) (t : ℝ) : ℝ :=
  signP y (circleCellSite β m (circleCellIndex β m t))

theorem circleCellTag_meas (β : ℝ) (m : ℕ) : Measurable (circleCellTag β m) :=
  (Measurable.of_discrete (f:=circleDropTerminal m)).comp (circleCellIndex_meas β m)

theorem circleAlias_joint_meas (β : ℝ) (m : ℕ) :
    Measurable (Function.uncurry (circleAliasSignal β m)) := by
  have ht : Measurable (fun t => circleCellSite β m (circleCellTag β m t).castSucc) :=
    (Measurable.of_discrete (f := fun i : Fin (m+1) => circleCellSite β m i.castSucc)).comp
      (circleCellTag_meas β m)
  exact (signJointP proofGridP).comp (measurable_fst.prodMk (ht.comp measurable_snd))

theorem circleFull_joint_meas (β : ℝ) (m : ℕ) :
    Measurable (Function.uncurry (circleFullSignal β m)) := by
  have ht : Measurable (fun t => circleCellSite β m (circleCellIndex β m t)) :=
    (Measurable.of_discrete (f := circleCellSite β m)).comp (circleCellIndex_meas β m)
  exact (signJointP proofGridP).comp (measurable_fst.prodMk (ht.comp measurable_snd))

private theorem dropTerminal_castSucc (m : ℕ) {i : Fin (m+2)} (h : i.val<m+1) :
    (circleDropTerminal m i).castSucc=i := by
  unfold circleDropTerminal
  rw [dif_pos h]
  rfl

theorem circleAlias_eq_full_of_close (β : ℝ) (m : ℕ) {y : PathP}
    (hy : y∈physicalLoopEvent β) (t : ℝ) :
    circleAliasSignal β m y t = circleFullSignal β m y t := by
  let i := circleCellIndex β m t
  change signP y (circleCellSite β m (circleDropTerminal m i).castSucc) =
    signP y (circleCellSite β m i)
  by_cases hi : i.val<m+1
  · rw [dropTerminal_castSucc m hi]
  · have hi' : i=Fin.last (m+1) := Fin.ext (le_antisymm (Nat.le_of_lt_succ i.isLt) (le_of_not_gt hi))
    have h0 : (circleDropTerminal m i).castSucc=0 := by
      unfold circleDropTerminal
      rw [dif_neg hi]
      rfl
    rw [h0,hi',(circleCellSite_endpoints β m).1,(circleCellSite_endpoints β m).2]
    exact congrArg sg hy

theorem circleAlias_interior_eventually {β T : ℝ} (hβ : 0<β) (hT : T<β/2)
    (y : PathP) {t : ℝ} (ht : t∈Icc (-T) T) :
    ∀ᶠ m in atTop,circleAliasSignal β m y t=signP y t := by
  have ht' : t∈Icc (-β/2) (β/2) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  filter_upwards [circleCellInterior_not_terminal hβ hT,circleCellSample_eq_eventually hβ y ht'] with m hm hs
  change signP y (circleCellSite β m (circleDropTerminal m (circleCellIndex β m t)).castSucc) = _
  rw [dropTerminal_castSucc m (hm t ht)]
  exact hs

theorem physicalLoopEvent_ae (μ : Measure PathP) (β : ℝ) :
    ∀ᵐ y ∂physicalLoopPrior μ β,y∈physicalLoopEvent β := by
  rw [ae_iff]
  change physicalLoopPrior μ β (physicalLoopEvent β)ᶜ=0
  rw [physicalLoopPrior,Measure.smul_apply,Measure.restrict_apply (physicalLoopEvent_meas β).compl,
    compl_inter_self,measure_empty,smul_eq_mul,mul_zero]

/-- The terminal grid value on the conditioned loop is literally the first
one. Consequently the same cyclic labels may be used in the true tilt,
not merely in a subsequential approximation. -/
theorem circleAlias_ratio_eq_full (μ : Measure PathP) (β T s t : ℝ)
    (m : ℕ) (K : ℝ → ℝ) :
    ratioP (physicalLoopPrior μ β)
      (fun y => Real.exp (sampleCellAction T K (circleAliasSignal β m) y))
      (fun y => circleAliasSignal β m y s*circleAliasSignal β m y t) =
    ratioP (physicalLoopPrior μ β)
      (fun y => Real.exp (sampleCellAction T K (circleFullSignal β m) y))
      (fun y => circleFullSignal β m y s*circleFullSignal β m y t) := by
  have ha : ∀ᵐ y ∂physicalLoopPrior μ β,
      sampleCellAction T K (circleAliasSignal β m) y =
        sampleCellAction T K (circleFullSignal β m) y := by
    filter_upwards [physicalLoopEvent_ae μ β] with y hy
    unfold sampleCellAction
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun q => by
      change circleAliasSignal β m y q.1 * K (q.1 - q.2) * circleAliasSignal β m y q.2 = _
      rw [circleAlias_eq_full_of_close β m hy q.1,circleAlias_eq_full_of_close β m hy q.2])
  unfold ratioP
  congr 1
  · apply integral_congr_ae
    filter_upwards [ha,physicalLoopEvent_ae μ β] with y hy hc
    rw [hy,circleAlias_eq_full_of_close β m hc s,circleAlias_eq_full_of_close β m hc t]
  · exact integral_congr_ae (ha.mono fun y hy => congrArg Real.exp hy)

end SKCold
end
#print axioms SKCold.circleAlias_eq_full_of_close
#print axioms SKCold.circleAlias_interior_eventually
#print axioms SKCold.circleAlias_ratio_eq_full
