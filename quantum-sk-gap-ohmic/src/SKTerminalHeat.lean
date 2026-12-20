module
public import SKGridIndependent

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}
def terminalLog (Γ β : ℝ) (X : Kern) (q u : ℝ) :=
  Real.log (expoZ (freeLoops 1 Γ β) (fun p => u*timeMean β 0 p +
    inner ℝ X (Qblock β p) - β^2*q/2 * timeMean β 0 p^2))

def massStep (w r : ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  if w = 0 then ∫ z, f (u+r*z ()) ∂white Unit
  else Real.log (∫ z, Real.exp (w*f (u+r*z ())) ∂white Unit) / w

theorem static_unit (hb : 0 < β) (p q : History 1) :
    inner ℝ (probeMark hb 0) (Rblock β p q) = timeMean β 0 p * timeMean β 0 q := by
  rw [static_project hb,static_formula]
  simp

theorem last_wick (hb : 0 < β) (D X : Kern) (q u : ℝ) (p : History 1) :
    Real.exp (u*timeMean β 0 p + inner ℝ X (Qblock β p) - β^2/2 * inner ℝ D (Qblock β p)) *
      Real.exp (β^2/2 * inner ℝ (D - q • probeMark hb 0) (Qblock β p)) =
    Real.exp (u*timeMean β 0 p + inner ℝ X (Qblock β p) - β^2*q/2*timeMean β 0 p^2) := by
  rw [← Real.exp_add,inner_sub_left,real_inner_smul_left,
    show inner ℝ (probeMark hb 0) (Qblock β p) = _ from static_unit hb p p]
  congr 1
  ring

theorem one_rank (β : ℝ) (p : History 1) : ∃ u, Qblock β p = clockRank u u := by
  have v : MemLp (fun t => spin p 0 (β*t)) 2 clock :=
    MemLp.of_bound ((measurable_of_finite (fun x : Cube 1 => s x 0)).comp
      (time_path p β)).aestronglyMeasurable 1 (Eventually.of_forall fun t => by
        change ‖spin p 0 (β*t)‖ ≤ _
        rw [Real.norm_eq_abs,abs_spin])
  let u := v.toLp _
  refine ⟨u,?_⟩
  apply Lp.ext
  filter_upwards [(separated_mem u u).coeFn_toLp,(cross_mem β p p).coeFn_toLp,
    Measure.quasiMeasurePreserving_fst.ae v.coeFn_toLp,
    Measure.quasiMeasurePreserving_snd.ae v.coeFn_toLp] with t h g i j
  change (cross_mem β p p).toLp _ t = (separated_mem u u).toLp _ t
  change u t.1 = spin p 0 (β*t.1) at i
  change u t.2 = spin p 0 (β*t.2) at j
  rw [h,g,separableTest,i,j]
  simp [crossQ,spin,overlap]

theorem remainder_variance (hb : 0 < β) (c : positiveClock (D - q • probeMark hb 0))
    (p : History 1) : 0 ≤ β^2*inner ℝ (D - q • probeMark hb 0) (Qblock β p) := by
  obtain ⟨u,r⟩ := one_rank β p
  rw [r,real_inner_comm]
  exact mul_nonneg (sq_nonneg _) (c.2 u)

theorem terminal_after_heat (hb : 0 < β) (Γ : ℝ) (D X : Kern) (q u : ℝ)
    (c : positiveClock (D - q • probeMark hb 0)) :
    let σ := fun p => Real.sqrt (β^2*inner ℝ (D - q • probeMark hb 0) (Qblock β p))
    Real.log (∫ p, Real.exp (u*timeMean β 0 p + inner ℝ X (Qblock β p) -
        β^2/2 * inner ℝ D (Qblock β p)) *
      (∫ z, Real.exp (σ p*z ()) ∂white Unit) ∂freeLoops 1 Γ β) = terminalLog Γ β X q u := by
  intro σ
  have r (p) : σ p ^ 2 = _ := Real.sq_sqrt (remainder_variance hb c p)
  apply congrArg Real.log
  apply integral_congr_ae
  filter_upwards with p
  have v := white_laplace (fun _ : Unit => σ p) 0
  simp only [Fintype.sum_unique,add_zero,r] at v
  rw [v,show β^2 * inner ℝ (D - q • probeMark hb 0) (Qblock β p) / 2 =
    β^2/2 * inner ℝ (D - q • probeMark hb 0) (Qblock β p) by ring]
  exact last_wick hb D X q u p

theorem affine_heat {w : ℝ} (h : 0 < w) (r u b : ℝ) :
    massStep w r (fun x => x+b) u = u+b+w*r^2/2 := by
  rw [massStep,if_neg h.ne']
  have g (z : Unit → ℝ) : w*(u+r*z ()+b) =
      (∑ i : Unit, w*r*z i)+w*(u+b) := by rw [Fintype.sum_unique];simp;ring
  simp_rw [g]
  rw [white_laplace (fun _ : Unit => w*r),Fintype.sum_unique,Real.log_exp]
  field_simp
  ring

-- REPORTS
end SK
end
end
#check SK.static_unit
#print axioms SK.static_unit
#check SK.last_wick
#print axioms SK.last_wick
#check SK.one_rank
#print axioms SK.one_rank
#check SK.remainder_variance
#print axioms SK.remainder_variance
#check SK.terminal_after_heat
#print axioms SK.terminal_after_heat
#check SK.affine_heat
#print axioms SK.affine_heat
