module
public import SKRAnnealed

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

def unrollCross (z : Rail n × Rail n) (x : ℝ × ℝ) :=
  overlap (unrollRail z.1 x.1) (unrollRail z.2 x.2)

theorem unroll_joint (n : ℕ) : Measurable (Function.uncurry (unrollCross (n:=n))) :=
  (measurable_of_finite (fun z : Cube n × Cube n => overlap z.1 z.2)).comp
    (((unrollRail_joint n).comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    ((unrollRail_joint n).comp (measurable_fst.snd.prodMk measurable_snd.snd)))

theorem unroll_mem (z : Rail n × Rail n) : MemLp (unrollCross z) 2 clock2 := by
  have b := (unroll_joint n).comp (measurable_const (a:=z) |>.prodMk
    (measurable_id (α:=ℝ × ℝ)))
  apply MemLp.of_bound b.aestronglyMeasurable 1
  filter_upwards with x
  change ‖unrollCross z x‖ ≤ 1
  rw [Real.norm_eq_abs]
  by_cases v : 0 < n
  · exact overlap_le v _ _
  obtain rfl : n=0 := by omega
  simp [unrollCross,overlap]

def decodeBlock (z : Rail n × Rail n) : Kern := (unroll_mem z).toLp _

theorem decode_exact (hb : 0 < β) (p q : History n) :
    decodeBlock (rail β p,rail β q) = Rblock β p q := by
  apply Lp.ext
  apply (unroll_mem _).coeFn_toLp.trans
  apply EventuallyEq.trans _ (cross_mem β p q).coeFn_toLp.symm
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae mem_unit_clock,
    Measure.quasiMeasurePreserving_snd.ae mem_unit_clock] with z e g
  exact congrArg₂ overlap (unrollRail_rail hb.le p e) (unrollRail_rail hb.le q g)

theorem decode_norm_meas (n : ℕ) (D : Kern) :
    Measurable (fun z : Rail n × Rail n => ‖decodeBlock z - D‖) := by
  have e (z : Rail n × Rail n) :
      ‖decodeBlock z - D‖^2 = ∫ y, (unrollCross z y - D y)^2 ∂clock2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (decodeBlock z) D,(unroll_mem z).coeFn_toLp] with x hx hr
    rw [Real.inner_apply,hx,Pi.sub_apply,decodeBlock,hr,sq]
  have a := ((unroll_joint n).sub ((Lp.stronglyMeasurable D).measurable.comp measurable_snd)).pow_const 2
  have u : Measurable (fun z : Rail n × Rail n => ∫ y, (unrollCross z y - D y)^2 ∂clock2) :=
    a.stronglyMeasurable.integral_prod_right'.measurable
  simpa only [← e,Real.sqrt_sq_eq_abs,abs_norm,Function.comp_def] using Real.continuous_sqrt.measurable.comp u

theorem decode_meas (n : ℕ) : Measurable (decodeBlock (n:=n)) := by
  apply measurable_of_isOpen
  intro U o
  let r := fun u : U => (Metric.isOpen_iff.mp o u u.2).choose
  have a (u : U) : 0 < r u ∧ Metric.ball u.val (r u) ⊆ U := (Metric.isOpen_iff.mp o u u.2).choose_spec
  have e : (⋃ u : U, Metric.ball u.val (r u)) = U :=
    Set.Subset.antisymm (Set.iUnion_subset fun u => (a u).2)
      (fun x h => Set.mem_iUnion.mpr ⟨⟨x,h⟩,Metric.mem_ball_self (a ⟨x,h⟩).1⟩)
  obtain ⟨S,t,w⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun u : U => Metric.ball u.val (r u)) (fun _ => Metric.isOpen_ball)
  rw [← e,← w,Set.preimage_iUnion₂]
  apply MeasurableSet.biUnion t
  intro u _
  simp only [Metric.ball,dist_eq_norm]
  exact measurableSet_lt (decode_norm_meas n u) measurable_const

-- REPORTS
end SK
end
end
#check SK.unroll_joint
#print axioms SK.unroll_joint
#check SK.unroll_mem
#print axioms SK.unroll_mem
#check SK.decode_exact
#print axioms SK.decode_exact
#check SK.decode_norm_meas
#print axioms SK.decode_norm_meas
#check SK.decode_meas
#print axioms SK.decode_meas
