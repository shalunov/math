module
public import SKColdPhysicalUpdateMonotone

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical
namespace SKCold

theorem pointRange_bdd (F : ℕ → ColdIterBath) (t : ℝ) :
    BddAbove (range fun j => (F j).val t) := by
  refine ⟨1,?_⟩
  rintro x ⟨j,rfl⟩
  exact (abs_le.mp ((F j).property.2 t)).2

def depthSupBath (F : ℕ → ColdIterBath) : ColdIterBath := by
  refine ⟨fun t => ⨆ j : ℕ,(F j).val t,Measurable.iSup (fun j => (F j).property.1),?_⟩
  intro t
  rw [abs_le]
  exact ⟨(abs_le.mp ((F 0).property.2 t)).1.trans (le_ciSup (pointRange_bdd F t) 0),
    ciSup_le (fun j => (abs_le.mp ((F j).property.2 t)).2)⟩

theorem le_depthSupBath (F : ℕ → ColdIterBath) (j : ℕ) (t : ℝ) :
    (F j).val t≤(depthSupBath F).val t := le_ciSup (pointRange_bdd F t) j

theorem depthSupBath_nonneg (F : ℕ → ColdIterBath) (hF : ∀ j t,0≤(F j).val t) (t : ℝ) :
    0≤(depthSupBath F).val t := (hF 0 t).trans (le_depthSupBath F 0 t)

theorem depthSupBath_tendsto (F : ℕ → ColdIterBath) (t : ℝ)
    (hF : Monotone (fun j => (F j).val t)) :
    Tendsto (fun j => (F j).val t) atTop (𝓝 ((depthSupBath F).val t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu : ∃ j,(depthSupBath F).val t-ε<(F j).val t := by
    by_contra! h
    have hS := ciSup_le h
    change (depthSupBath F).val t≤(depthSupBath F).val t-ε at hS
    linarith
  obtain ⟨j,hj⟩ := hu
  filter_upwards [eventually_ge_atTop j] with n hn
  have hh := hj.trans_le (hF hn)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (le_depthSupBath F n t))]
  linarith

def physicalCircleLeast {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) : ColdIterBath :=
  depthSupBath (physicalCircleIter prior hΓ hβ)

def physicalLineLeast (μ : Measure PathP) [IsProbabilityMeasure μ] : ColdIterBath :=
  depthSupBath (physicalFreeLineIter μ)

/-- Minimal physical circle fixed point exists by exact bounded-action convergence. -/
theorem physicalCircleLeast_fixed {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (t : ℝ) :
    (physicalCircleUpdate prior hΓ hβ (physicalCircleLeast prior hΓ hβ)).val t =
      (physicalCircleLeast prior hΓ hβ).val t := by
  let _ : IsProbabilityMeasure (physicalLoopPrior μ β) := physicalLoopPrior_probability prior hΓ hβ
  let F := physicalCircleIter prior hΓ hβ
  let S := physicalCircleLeast prior hΓ hβ
  let tp := centeredPhysicalLag β t
  have hF (u : ℝ) : Tendsto (fun j => (F j).val u) atTop (𝓝 (S.val u)) :=
    depthSupBath_tendsto F u (physicalCircleIter_mono prior hΓ hβ u)
  have hR : Tendsto (fun j => (F (j+1)).val t) atTop
      (𝓝 ((physicalCircleUpdate prior hΓ hβ S).val t)) :=
    freeResponse_limit (μ:=physicalLoopPrior μ β) (B:=1) (M:=1)
      (fun j => (F j).property.1) S.property.1 (fun j => (F j).property.2)
      S.property.2 hF (β/2) ((signCoordP 0).mul (signCoordP tp)) (fun y => by
        rw [abs_mul,signUnitP,signUnitP,one_mul])
  have hs : Tendsto (fun j : ℕ=>j+1) atTop atTop :=
    tendsto_atTop.mpr (fun n => (eventually_ge_atTop n).mono (fun j hj => by omega))
  exact tendsto_nhds_unique hR ((hF t).comp hs)

/-- Minimal physical line fixed point: commute increasing depth with the
cofinal free-window supremum using a bounded DCT on each fixed window. -/
theorem physicalLineLeast_fixed {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (t : ℝ) :
    (physicalFreeLineUpdate μ (physicalLineLeast μ)).val t=(physicalLineLeast μ).val t := by
  let F := physicalFreeLineIter μ
  let S := physicalLineLeast μ
  have hF (u : ℝ) : Tendsto (fun j => (F j).val u) atTop (𝓝 (S.val u)) :=
    depthSupBath_tendsto F u (physicalFreeLineIter_mono prior hΓ u)
  apply le_antisymm
  · change (⨆ T : ℕ,containedFreeWindowResponse μ S T t)≤S.val t
    apply ciSup_le
    intro T
    by_cases hT : |t|<(T:ℝ)
    · rw [containedFreeWindowResponse,if_pos hT]
      have hD := freeResponse_limit (μ:=μ) (B:=1) (M:=1)
        (fun j => (F j).property.1) S.property.1 (fun j => (F j).property.2)
        S.property.2 hF T ((signCoordP 0).mul (signCoordP t)) (fun y => by
          simp only [Pi.mul_apply,abs_mul,signUnitP,signUnitP,one_mul,le_refl])
      apply le_of_tendsto' hD
      intro j
      have hb : BddAbove (range fun d : ℕ => containedFreeWindowResponse μ (F j) d t) := by
        refine ⟨1,?_⟩
        rintro x ⟨d,rfl⟩
        exact (abs_le.mp (containedFreeWindowResponse_abs (F j) d t)).2
      have hl : containedFreeWindowResponse μ (F j) T t≤(F (j+1)).val t := le_ciSup hb T
      change freeResponse μ (T:ℝ) (F j).val (fun y => signP y 0*signP y t)≤(depthSupBath F).val t
      simpa only [containedFreeWindowResponse,if_pos hT] using
        hl.trans (le_depthSupBath F (j+1) t)
    · rw [containedFreeWindowResponse,if_neg hT]
      exact (abs_le.mp (S.property.2 t)).1
  · change (⨆ j : ℕ,(F j).val t)≤_
    apply ciSup_le
    intro j
    apply (physicalFreeLineIter_mono prior hΓ t (Nat.le_succ j)).trans
    exact physicalFreeLineUpdate_mono prior hΓ (physicalFreeLineIter_nonneg prior hΓ j)
      (le_depthSupBath F j) t

theorem physicalCircleLeast_le_super {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) {K : ColdIterBath}
    (hK : ∀ t,0≤K.val t) (hS : ∀ t,(physicalCircleUpdate prior hΓ hβ K).val t≤K.val t)
    (t : ℝ) : (physicalCircleLeast prior hΓ hβ).val t≤K.val t := by
  have hN (j : ℕ) : ∀ u,(physicalCircleIter prior hΓ hβ j).val u≤K.val u := by
    induction j with
    | zero => exact hK
    | succ j ih =>
      intro u
      exact (physicalCircleUpdate_mono prior hΓ hβ (physicalCircleIter_nonneg prior hΓ hβ j) ih u).trans (hS u)
  exact ciSup_le (fun j => hN j t)

theorem physicalLineLeast_le_super {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) {K : ColdIterBath}
    (hK : ∀ t,0≤K.val t) (hS : ∀ t,(physicalFreeLineUpdate μ K).val t≤K.val t)
    (t : ℝ) : (physicalLineLeast μ).val t≤K.val t := by
  have hN (j : ℕ) : ∀ u,(physicalFreeLineIter μ j).val u≤K.val u := by
    induction j with
    | zero => exact hK
    | succ j ih =>
      intro u
      exact (physicalFreeLineUpdate_mono prior hΓ (physicalFreeLineIter_nonneg prior hΓ j) ih u).trans (hS u)
  exact ciSup_le (fun j => hN j t)

end SKCold
end
#print axioms SKCold.depthSupBath_tendsto
#print axioms SKCold.physicalCircleLeast_fixed
#print axioms SKCold.physicalLineLeast_fixed
#print axioms SKCold.physicalCircleLeast_le_super
#print axioms SKCold.physicalLineLeast_le_super
