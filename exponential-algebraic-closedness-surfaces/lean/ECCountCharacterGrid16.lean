module
public import ECCountUniformBranchBox16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix Module
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas Normal14
variable {n d:ℕ}
def scaledRows (B:Rows d n)(m:ℕ) : Fin d→Vec n:=fun j i=>(B j i:ℂ)/(m:ℂ)

theorem branch_character (B:Rows d n) (m:ℕ)(hm:m≠0) (p y:Vec n)(pt:Torus p)(yt:Torus y)(j:Fin d):
    monMap B y j= monMap B p j*Complex.exp ((m:ℂ)*((Matrix.of (scaledRows B m)).mulVec (liftedLog p y)) j):=by
  have nz:(m:ℂ)≠0:=by exact_mod_cast hm
  have spell:(m:ℂ)*((Matrix.of (scaledRows B m)).mulVec (liftedLog p y)) j =lin (B j) (liftedLog p y):=by
    simp only [Matrix.mulVec,dotProduct,scaledRows,Matrix.of_apply,lin,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k _;field_simp
  rw [spell,←chi_expo]
  have eq(i):expo (liftedLog p y) i=(p i)⁻¹*y i:=Complex.exp_log (mul_ne_zero (inv_ne_zero (pt i)) (yt i))
  simp only [monMap,chi,eq,←Finset.prod_mul_distrib,← mul_zpow]
  apply Finset.prod_congr rfl;intro i _;rw [←mul_assoc,mul_inv_cancel₀ (pt i),one_mul]

def periodGrid (m q:ℕ) (v:Vec d)(k:Fin d→Fin q):Vec d:=fun j=>(v j+(k j:ℕ)*turn)/(m:ℂ)
theorem grid_norm {m q:ℕ}(hm:0<m)(v:Vec d)(j:Fin d→Fin q)(ε:ℝ)(ep:0<ε)
    (small:‖v‖+(q:ℝ)*‖turn‖<ε*(m:ℝ)):‖periodGrid m q v j‖<ε:=by
  rw [pi_norm_lt_iff ep]
  intro i
  change ‖(v i+((j i:ℕ):ℂ)*turn)/(m:ℂ)‖<_
  rw [norm_div,Complex.norm_natCast,div_lt_iff₀ (by exact_mod_cast hm)]
  apply lt_of_le_of_lt _ small
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_natCast]
  exact add_le_add (norm_le_pi_norm v i) (mul_le_mul_of_nonneg_right (by exact_mod_cast (j i).isLt.le) (norm_nonneg _))

theorem grid_inj {m q:ℕ}(hm:m≠0)(v:Vec d):Function.Injective (periodGrid m q v):=by
  intro a b h;funext i;apply Fin.ext
  have ee:=congrFun h i
  change (v i+((a i:ℕ):ℂ)*turn)/(m:ℂ)=(v i+((b i:ℕ):ℂ)*turn)/(m:ℂ) at ee
  have tn:turn≠0:=by simp [turn,Real.pi_ne_zero]
  have fin:=mul_right_cancel₀ tn (add_left_cancel ((div_left_inj' (show (m:ℂ)≠0 by exact_mod_cast hm)).mp ee))
  exact_mod_cast fin

theorem grid_exp {m q:ℕ}(hm:m≠0)(v:Vec d)(j:Fin d→Fin q)(i:Fin d):
    Complex.exp ((m:ℂ)*periodGrid m q v j i)=Complex.exp (v i):=by
  have nz:(m:ℂ)≠0:=by exact_mod_cast hm
  change Complex.exp ((m:ℂ)*((v i+((j i:ℕ):ℂ)*turn)/(m:ℂ)))=_
  rw [show (m:ℂ)*((v i+((j i:ℕ):ℂ)*turn)/(m:ℂ))=v i+((j i:ℕ):ℂ)*turn by field_simp]
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨((j i:ℕ):ℤ),?_⟩
  simp [turn]

theorem number_of_lifts (B:Rows d n) (p:Vec n)(pt:Torus p)(S:Set (Vec n)) {m q:ℕ}(hm:0<m)
    (ε:ℝ)(ep:0<ε) (full:∀w:Vec d,‖w‖<ε→∃y∈S,Torus y∧(Matrix.of (scaledRows B m)).mulVec (liftedLog p y)=w)
    (v:Vec d)(small:‖v‖+(q:ℝ)*‖turn‖<ε*(m:ℝ)):
    ∃e:(Fin d→Fin q)↪Vec n,∀j,e j∈S∧monMap B (e j)=monMap B p*expo v:=by
  choose f fs ft value using fun j=>full (periodGrid m q v j) (grid_norm hm v j ε ep small)
  have inj:Function.Injective f:=by
    intro i j eq;apply grid_inj hm.ne' v
    rw [←value i,←value j,eq]
  refine ⟨⟨f,inj⟩,fun j=>⟨fs j,?_⟩⟩
  funext i;change monMap B (f j) i=monMap B p i*Complex.exp (v i)
  rw [branch_character B m hm.ne' p (f j) pt (ft j),value j,grid_exp hm.ne']
end EAC.ResultI.Phase15
end
