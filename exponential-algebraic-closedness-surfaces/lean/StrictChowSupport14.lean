module
public import StrictProjectiveReturn14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Return14
variable {d n m q a : ℕ}
abbrev Blocks (q n : ℕ) := Fin q × Option (Fin n) → ℂ
abbrev Exponents (q n m : ℕ) := Fin m → Fin q × Option (Fin n) → ℕ

/-- Homogeneous hyperplane coefficients in the standard affine chart [1:y].
Their intercept is varied, not the slopes; thus all test hyperplanes continue
to pass through a prescribed moving point, including multiple points. -/
def through (h : Fin q→Vec n) (y : Vec n) : Blocks q n :=
  fun b=>match b.2 with
  | none => -∑i,h b.1 i * y i
  | some i => h b.1 i

def chowEval (v : Exponents q n m) (c : Vec m) (H : Blocks q n) : ℂ :=
  ∑ i,c i * ∏ b,H b ^ v i b

/-- Intrinsic complex support test for a finite Chow-coordinate record in
one ambient affine chart: all q hyperplanes through y are tested. -/
def incidenceSupport (v : Exponents q n m) (c : Vec m) : Set (Vec n) :=
  {y | ∀h : Fin q→Vec n,chowEval v c (through h y)=0}

theorem through_continuous (h : Fin q→Vec n) : Continuous (through h) := by
  apply continuous_pi
  rintro ⟨l,b⟩
  cases b <;> simp only [through] <;> fun_prop

theorem eval_continuous (v : Exponents q n m) (h : Fin q→Vec n) :
    Continuous (fun p : Vec m × Vec n=>chowEval v p.1 (through h p.2)) := by
  have ht := through_continuous h
  unfold chowEval
  fun_prop

theorem uniformly_constant_moving {E F : Type} [PseudoMetricSpace F]
    {S : Set E} {f : ℕ→E→F} {c : F} (h : TendstoUniformlyOn f (fun _=>c) atTop S)
    {j : ℕ→ℕ} (top : Tendsto j atTop atTop) {z : ℕ→E} (mem : ∀i,z i∈S) :
    Tendsto (fun i=>f (j i) (z i)) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  filter_upwards [top.eventually (Metric.tendstoUniformlyOn_iff.mp h ε pos)] with i hi
  exact (dist_comm _ _).trans_lt (hi _ (mem i))

/-- Uniform finite Chow-coefficient convergence implies upper incidence
support convergence even for an arbitrary moving parameter in the box.
No radical ideal membership or reduced/smooth limit is assumed. -/
theorem chow_upper {T E : Type} (K : ℕ→Set T) (c : ℕ→T→Vec n) (param : ℕ→T→E)
    (box : Set E) (C : ℕ→E→Vec m) (s : Vec m) (v : Exponents q n m)
    (bounds : ∀j,∀x∈K j,param j x∈box)
    (inc : ∀j,∀x∈K j,c j x ∈ incidenceSupport v (C j (param j x)))
    (coeff : TendstoUniformlyOn C (fun _=>s) atTop box) :
    UpperSupport K c (incidenceSupport v s) := by
  intro j jt x mem y lim h
  have θ := uniformly_constant_moving coeff jt (fun i=>bounds _ _ (mem i))
  have tend := (eval_continuous v h).continuousAt.tendsto.comp (θ.prodMk_nhds lim)
  have eq : (fun l=>chowEval v (C (j l) (param (j l) (x l))) (through h (c (j l) (x l)))) = fun _=>0 := by
    funext l; exact inc _ _ (mem l) h
  apply tendsto_nhds_unique tend
  change Tendsto (fun l=>chowEval v (C (j l) (param (j l) (x l))) (through h (c (j l) (x l)))) atTop (𝓝 0)
  rw [eq]
  exact tendsto_const_nhds
end EAC.ResultI.Return14
end
