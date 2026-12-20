module
public import SKTensorVariance

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

theorem film_tame (v : Cube n) (β : ℝ) :
    Tame (fun z : History n × ℝ => film v z.1 (β*z.2)) := by
  unfold film fieldSum
  apply tame_sum
  intro i
  refine tame_mul ?_ (tame_const (s v i))
  exact ⟨(spin_joint n i).comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)),
    1,fun _ => (abs_spin ..).le⟩

def filmCost (β : ℝ) (v : Cube n) (p : History n) (y : ℝ × ℝ) :=
  film v p (β*y.1)*film v p (β*y.1) - film v p (β*y.1)*film v p (β*y.2)

theorem cost_tame (β : ℝ) (v : Cube n) : Tame (Function.uncurry (filmCost β v)) := by
  have a := pair_tame (r:=fun z : History n × ℝ × ℝ => (z.1,z.2.1))
    (film_tame v β) (measurable_fst.prodMk measurable_snd.fst)
  have b := pair_tame (r:=fun z : History n × ℝ × ℝ => (z.1,z.2.2))
    (film_tame v β) (measurable_fst.prodMk measurable_snd.snd)
  exact tame_sub (tame_mul a a) (tame_mul a b)

theorem film_deficit_le (d : Cube n → ℝ) (v : Cube n) (hg : 0 ≤ Γ) (hb : 0 < β)
    {y : ℝ × ℝ} (h : y.1 ∈ Icc (0:ℝ) 1 ∧ y.2 ∈ Icc (0:ℝ) 1) :
    (∫ p, filmCost β v p y ∂gibbsLoops d Γ β) ≤ (β*(2*Γ*n))*arcLoss y := by
  have := gibbs_probability d hg hb.le
  have m (u : ℝ) (e : u ∈ Icc (0:ℝ) 1) : β*u ∈ Icc 0 β :=
    ⟨mul_nonneg hb.le e.1,mul_le_of_le_one_right hb.le e.2⟩
  have p := m _ h.1
  have q := m _ h.2
  have a := tame_col (film_tame v β) y.1
  have b := tame_col (film_tame v β) y.2
  unfold filmCost
  rw [integral_sub (tame_int (tame_mul a a)) (tame_int (tame_mul a b)),
    path_pair d v hg p p,path_pair d v hg p q,sub_self,abs_zero]
  have t : |β*y.2-β*y.1| ∈ Icc 0 β :=
    ⟨abs_nonneg _,abs_le.mpr ⟨by linarith [p.2,q.1],by linarith [q.2,p.1]⟩⟩
  refine (probe_deficit d v hg hb t).trans_eq ?_
  rw [← mul_sub,abs_mul,abs_of_pos hb,arcLoss,bench]
  field_simp

theorem signed_clock_variance (d : Cube n → ℝ) (v : Cube n) (hg : 0 ≤ Γ) (hb : 0 < β) :
    (∫ p, clockVar clock (fun t => film v p (β*t)) ∂gibbsLoops d Γ β) ≤ Γ*β*n/3 := by
  have := gibbs_probability d hg hb.le
  have e (p : History n) : clockVar clock (fun t => film v p (β*t)) =
      ∫ y, filmCost β v p y ∂clock2 := var_diff clock (tame_row (film_tame v β) p)
  simp_rw [e]
  rw [integral_integral_swap (f:=filmCost β v) (tame_int (cost_tame β v))]
  have m := tame_avg (tame_swap (cost_tame β v)) (gibbsLoops d Γ β)
  refine (integral_mono_ae (tame_int m) (arc_int.const_mul (β*(2*Γ*n)))
    (ae_clock.mono fun _ h => film_deficit_le d v hg hb h)).trans_eq ?_
  rw [integral_const_mul,arc_integral]
  ring

theorem one_replica_projection (hn : 0 < n) (d : Cube n → ℝ) (v : Cube n)
    (hg : 0 ≤ Γ) (hb : 0 < β) :
    (∫ p, clockVar clock (fun t => overlap (spinPath p (β*t)) v) ∂gibbsLoops d Γ β) ≤
      Γ*β/(3*n) := by
  change (∫ p, clockVar clock (fun t => film v p (β*t) / n) ∂gibbsLoops d Γ β) ≤ _
  simp_rw [fun p : History n => var_div clock (fun t => film v p (β*t)) n]
  rw [integral_div]
  refine (div_le_div_of_nonneg_right (signed_clock_variance d v hg hb) (sq_nonneg _)).trans_eq ?_
  field_simp

-- REPORTS
end SK
end
end
#check SK.film_tame
#print axioms SK.film_tame
#check SK.cost_tame
#print axioms SK.cost_tame
#check SK.film_deficit_le
#print axioms SK.film_deficit_le
#check SK.signed_clock_variance
#print axioms SK.signed_clock_variance
#check SK.one_replica_projection
#print axioms SK.one_replica_projection
