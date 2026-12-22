module
public import StrictMovingPencil14
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {n q m : ℕ}
abbrev HBlocks (q N : ℕ) := Fin q → Vec N
abbrev HExp (q N m : ℕ) := Fin m→Fin q × Fin N→ℕ

def HEval {N : ℕ} (v : HExp q N m) (c : Vec m) (H : HBlocks q N) : ℂ :=
  ∑i,c i * ∏ b : Fin q × Fin N,(H b.1 b.2) ^ v i b

def hdot {N : ℕ} (L y : Vec N) := ∑ i,L i * y i
def Through {N : ℕ} (H : HBlocks q N) (y : Vec N) := ∀l,hdot (H l) y=0

def HSupport {N : ℕ} (v : HExp q N m) (c : Vec m) : Set (Vec N) :=
  {y | ∀H : HBlocks q N,Through H y→HEval v c H=0}

theorem heval_ct {N : ℕ} (v : HExp q N m) :
    Continuous (fun p : Vec m × HBlocks q N=>HEval v p.1 p.2) := by unfold HEval; fun_prop

theorem dot_ct {N : ℕ} : Continuous (fun p : Vec N × Vec N=>hdot p.1 p.2) := by unfold hdot; fun_prop

/-- Move each input test hyperplane by changing only its pth coefficient. -/
def follow {N : ℕ} (H : HBlocks q N) (p : Fin N) (z : Vec N) : HBlocks q N :=
  fun l i=> H l i - if i=p then hdot (H l) z/z p else 0

theorem follow_through {N : ℕ} (H : HBlocks q N) (p : Fin N) (z : Vec N) (nz : z p ≠ 0) :
    Through (follow H p z) z := by
  intro l
  dsimp only [hdot,follow]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  simp [ite_mul,hdot,div_mul_cancel₀ _ nz]

theorem follow_at {N : ℕ} (H : HBlocks q N) {z : Vec N} (p : Fin N) (h : Through H z) : follow H p z=H := by
  ext l i
  simp [follow,h l]

theorem follow_ct {N : ℕ} (H : HBlocks q N) (p : Fin N) {z : Vec N} (nz : z p≠0) :
    ContinuousAt (follow H p) z := by
  apply continuousAt_pi.mpr
  intro l
  apply continuousAt_pi.mpr
  intro i
  by_cases eq : i=p
  · simpa [follow,eq,hdot,Pi.sub_def,Pi.div_def,Function.comp_def] using
      (continuousAt_const (y := H l i)).sub
        (((dot_ct (N:=N)).comp (continuous_const.prodMk continuous_id)).continuousAt.div
          (continuous_apply p).continuousAt nz)
  · simp [follow,eq,continuousAt_const]

/-- Upper support for genuinely projective cycles, including points
whose zeroth coordinate vanishes. Works at every nonzero limiting
homogeneous representative, no fixed affine chart for the sequence. -/
theorem projective_upper {N : ℕ} (v : HExp q N m) (C : ℕ→Vec m) (s : Vec m)
    (Y : ℕ→Set (Vec N)) (co : Tendsto C atTop (𝓝 s)) (inc : ∀j,Y j ⊆ HSupport v (C j))
    {j : ℕ→ℕ} (top : Tendsto j atTop atTop) {y : ℕ→Vec N} (mem : ∀k,y k∈Y (j k))
    {z : Vec N} (nz : z≠0) (lim : Tendsto y atTop (𝓝 z)) : z∈HSupport v s := by
  obtain ⟨p,np⟩ : ∃p,z p≠0 := by by_contra! h; exact nz (funext h)
  intro H through
  have ct := (follow_ct H p np).tendsto.comp lim
  rw [follow_at H p through] at ct
  have h := (heval_ct v).continuousAt.tendsto.comp ((co.comp top).prodMk_nhds ct)
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_pi_nhds.mp lim p).eventually_ne np] with k hp
  exact (inc _ (mem k) _ (follow_through H p _ hp)).symm

/-- Numerical homogeneous form restricted to an arbitrary affine pencil.
A common finite bound on degrees is immediate from its fixed monomial list. -/
def affinePencil {N : ℕ} (H J : HBlocks q N) (t : ℂ) : HBlocks q N := fun l i=>H l i + t*(J l i - H l i)
def pencilBasis {N : ℕ} (v : HExp q N m) (H J : HBlocks q N) (i : Fin m) : Polynomial ℂ :=
  ∏ b : Fin q × Fin N,(C (H b.1 b.2) + X*C (J b.1 b.2 - H b.1 b.2))^v i b

theorem basis_eval {N : ℕ} (v : HExp q N m) (H J : HBlocks q N) (c : Vec m) (t : ℂ) :
    (pencil (pencilBasis v H J) c).eval t = HEval v c (affinePencil H J t) := by
  simp [pencil_eval,pencilBasis,HEval,affinePencil,Polynomial.eval_prod]

theorem pencil_bound {N : ℕ} (v : HExp q N m) (H J : HBlocks q N) :
    ∃ M : ℕ,∀ c : Vec m,(pencil (pencilBasis v H J) c).natDegree≤M := by
  refine ⟨Finset.univ.sup (fun i=>(pencilBasis v H J i).natDegree),fun c=>?_⟩
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (Polynomial.natDegree_C_mul_le ..).trans (Finset.le_sup (f:=fun i=>(pencilBasis v H J i).natDegree) hi)
end EAC.ResultI.Return14
end
