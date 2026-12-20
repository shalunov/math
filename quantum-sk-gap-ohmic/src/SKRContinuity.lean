module
public import SKRStationary

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


theorem tape_at_regular {n : ℕ} (x : Cube n) (k : ℕ) (r : Tape n k) (h : misses t k r) :
    ∀ᶠ u in 𝓝 t, pathAt u x k r = pathAt t x k r := by
  induction k generalizing x with
  | zero => exact Eventually.of_forall (fun _ => rfl)
  | succ k ih =>
    change Fin n × ℝ × Tape n k at r
    change r.2.1 ≠ t ∧ misses t k r.2.2 at h
    rcases lt_or_gt_of_ne h.1 with e | e
    · filter_upwards [lt_mem_nhds e,ih (Micro.flip r.1 x) r.2.2 h.2] with v hv he
      simp only [pathAt,if_neg (not_lt.mpr (show r.2.1 < v from hv).le),if_neg e.not_gt,he]
    · filter_upwards [gt_mem_nhds e] with v hv
      simp only [pathAt,if_pos (show v < r.2.1 from hv),if_pos e]

theorem conditional_ac (Γ β : ℝ) (X : Kern) (q y : ℝ) :
    conditionalSite Γ β X q y ≪ freeLoops 1 Γ β := by
  intro A hA
  rw [conditionalSite,reweight,Measure.smul_apply,withDensity_absolutelyContinuous _ _ hA,smul_zero]

theorem conditional_spin_regular (Γ β : ℝ) (X : Kern) (q y t : ℝ) :
    ∀ᵐ p ∂conditionalSite Γ β X q y, ContinuousAt (spin p 0) t := by
  filter_upwards [(conditional_ac Γ β X q y).ae_le (jump_null (0 : Cube 1 → ℝ) Γ β t)] with p hp
  apply tendsto_const_nhds.congr'
  filter_upwards [tape_at_regular p.start p.count p.tape hp] with r hr
  exact congrArg (fun x => SK.s x 0) hr.symm

theorem site_pair_formula (Γ β : ℝ) (X : Kern) (q y : ℝ) (v : ℝ × ℝ) :
    siteDyad Γ β X q y v = ∫ ξ, spin ξ 0 (β*v.1)*spin ξ 0 (β*v.2) ∂conditionalSite Γ β X q y := by
  simp [siteDyad,crossQ,overlap,spin]

theorem site_continuous (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q y : ℝ) :
    Continuous (siteDyad Γ β X q y) := by
  have := conditional_prob hg hb X q y
  rw [show siteDyad Γ β X q y = _ from funext (site_pair_formula Γ β X q y)]
  apply continuous_iff_continuousAt.mpr
  intro v
  apply continuousAt_of_dominated (bound:=fun _ => 1)
  · exact Eventually.of_forall fun x => ((spin_m 0 _).mul (spin_m 0 _)).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      simp [Real.norm_eq_abs,abs_spin]
  · exact integrable_const _
  filter_upwards [conditional_spin_regular Γ β X q y (β*v.1),
    conditional_spin_regular Γ β X q y (β*v.2)] with p hp hq
  exact (hp.comp (f:=fun z : ℝ × ℝ => β*z.1) (continuousAt_const.mul continuousAt_fst)).mul
    (hq.comp (f:=fun z : ℝ × ℝ => β*z.2) (continuousAt_const.mul continuousAt_snd))

theorem averaged_continuous (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q : ℝ)
    (η : ProbabilityMeasure ℝ) : Continuous (averagedDyad Γ β X q η) := by
  obtain ⟨m,B,b⟩ := site_dyad_tame hg hb X q
  apply continuous_of_dominated (bound:=fun _ => B)
  · intro v
    exact (m.comp (measurable_id.prodMk (measurable_const (a:=v)))).aestronglyMeasurable
  · exact fun v => Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (b (y,v))
  · exact integrable_const _
  exact Eventually.of_forall fun y => site_continuous hg hb X q y

-- REPORTS
end SK
end
end
#check SK.tape_at_regular
#print axioms SK.tape_at_regular
#check SK.conditional_ac
#print axioms SK.conditional_ac
#check SK.conditional_spin_regular
#print axioms SK.conditional_spin_regular
#check SK.site_pair_formula
#print axioms SK.site_pair_formula
#check SK.site_continuous
#print axioms SK.site_continuous
#check SK.averaged_continuous
#print axioms SK.averaged_continuous
