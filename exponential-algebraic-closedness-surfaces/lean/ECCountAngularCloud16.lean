module
public import ECCountGridCluster16
@[expose] public section
noncomputable section
open scoped ENNReal
open Set Filter Topology Metric MeasureTheory Matrix
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.General16 Normal14
variable {d n:ℕ}
def realRowsAt (N:Matrix (Fin d) (Fin n) ℝ)(m:ℕ):Matrix (Fin d) (Fin n) ℝ:=fun j i=>(roundedRows N m j i:ℝ)/m
def argvec (y:Vec n):Space n:=fun i=>(y i).arg

theorem true_angle (N:Matrix (Fin d) (Fin n) ℝ){m:ℕ}(mp:0<m){y:Vec n}(ty:Torus y)(j:Fin d):
    (realRowsAt N m).mulVec (argvec y) j=
      2*Real.pi*gridCenter m (branchKey (roundedRows N m) y) j+
      ((monMap (roundedRows N m) y j).arg/(m:ℝ)):=by
  let B:=roundedRows N m
  have h:=congrArg Complex.im (key_equation B ty j)
  simp [rawPhase,lin,Complex.mul_im,Complex.mul_re,Complex.log_im,turn] at h
  change (∑i,(B j i:ℝ)/(m:ℝ)*(y i).arg)=2*Real.pi*((branchKey B y j:ℝ)/m)+_
  simp_rw [div_mul_eq_mul_div];rw [←Finset.sum_div]
  apply (div_eq_iff (by exact_mod_cast mp.ne' : (m:ℝ)≠0)).mpr
  generalize (monMap (roundedRows N m) y j).arg=b at *
  dsimp only [B] at *
  field_simp; linarith

theorem round_bound (x:ℝ){m:ℕ}(mp:0<m):|((⌊(m:ℝ)*x⌋:ℤ):ℝ)/m|≤|x|+1:=by
  have p:0<(m:ℝ):=by exact_mod_cast mp
  have one:1≤(m:ℝ):=by exact_mod_cast mp
  rw [abs_le];constructor
  · apply (le_div_iff₀ p).mpr
    have h:=Int.lt_floor_add_one ((m:ℝ)*x)
    nlinarith [mul_nonneg p.le (show 0≤|x|+x by linarith [neg_abs_le x])]
  · apply (div_le_iff₀ p).mpr
    nlinarith [Int.floor_le ((m:ℝ)*x),mul_nonneg p.le (sub_nonneg.mpr (le_abs_self x))]

theorem branch_box (N:Matrix (Fin d) (Fin n) ℝ):∃R:ℝ,∀m:ℕ,0<m→∀y:Vec n,Torus y→
    ‖gridCenter m (branchKey (roundedRows N m) y)‖≤R:=by
  let cval (j:Fin d):=∑i:Fin n,(|N j i|+1)*Real.pi
  let K:=∑j,cval j
  have cp(j):0≤cval j:=Finset.sum_nonneg (fun i _=>by positivity)
  have kn:0≤K:=Finset.sum_nonneg (fun j _=>cp j)
  refine ⟨(K+Real.pi)/(2*Real.pi),fun m mp y ty=>?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have bd:|(realRowsAt N m).mulVec (argvec y) j|≤cval j:=by
    change |∑i:Fin n,realRowsAt N m j i*(y i).arg|≤∑i:Fin n,(|N j i|+1)*Real.pi
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum;intro i _
    rw [abs_mul]
    exact mul_le_mul (round_bound (N j i) mp) (Complex.abs_arg_le_pi _) (abs_nonneg _) (by positivity)
  have au:|((monMap (roundedRows N m) y j).arg/(m:ℝ))|≤Real.pi:=by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ)≤m)]
    apply (div_le_iff₀ (by exact_mod_cast mp : 0<(m:ℝ))).mpr
    exact (Complex.abs_arg_le_pi _).trans (le_mul_of_one_le_right Real.pi_pos.le (by exact_mod_cast mp))
  have e:=true_angle N mp ty j
  have k0:cval j≤K:=Finset.single_le_sum (fun i _=>cp i) (Finset.mem_univ j)
  rw [Real.norm_eq_abs,le_div_iff₀ (by positivity),mul_comm,←abs_of_pos (show 0<2*Real.pi by positivity),←abs_mul]
  have v:=abs_sub ((realRowsAt N m).mulVec (argvec y) j) ((monMap (roundedRows N m) y j).arg/(m:ℝ))
  rw [show (realRowsAt N m).mulVec (argvec y) j-(monMap (roundedRows N m) y j).arg/(m:ℝ)=_ from (eq_sub_of_add_eq e.symm).symm] at v
  linarith
end EAC.ResultI.Phase15
end


