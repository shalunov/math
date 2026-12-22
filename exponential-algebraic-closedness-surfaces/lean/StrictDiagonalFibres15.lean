module
public import StrictMixedChow15
public import StrictChowAction14
public import StrictActualChow14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Return14
variable {n m q N : ℕ}
def diagV (D z : Vec N) : Vec N := fun i=>D i*z i
def diagAffine (D : Vec (n+1)) (x:Vec n) : Vec n := fun i=>D i.succ*x i/D 0
def coneTranslate (X : Set (Vec n)) (D : Vec (n+1)) : Set (Vec (n+1)) :=
  {u | ∃z∈projectiveLocus X, ∃a:ℂ,a≠0 ∧ u=a • diagV D z}

theorem through_scale {H:HBlocks q N} {y:Vec N} {a:ℂ} (na:a≠0) : Through H (a • y) ↔ Through H y := by
  unfold Through hdot
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (H _ _) a _,←Finset.mul_sum,mul_eq_zero,na,false_or]

theorem diag_nz (D:Vec N) (nd:∀i,D i≠0) {z:Vec N} (nz:z≠0) : diagV D z≠0 := by
  intro h; apply nz; funext i
  exact (mul_eq_zero.mp (congrFun h i)).resolve_left (nd i)

theorem cone_incidence (v:HExp q (n+1) m) (c:Vec m) (X:Set (Vec n)) (D:Vec (n+1)) (nd:∀i,D i≠0)
    (h:∀H,HEval v c H=0 ↔∃z∈projectiveLocus X,‖z‖=1∧Through H z) :
    ∀H, HEval v (scaledRecord v c D) H=0 ↔ ∃z∈coneTranslate X D,‖z‖=1∧Through H z := by
  intro H
  rw [scaled_heval,h]
  constructor
  · rintro ⟨z,hz,norm,th⟩
    have nz:z≠0:=by intro e; simp [e] at norm
    let w:=diagV D z
    have nn:‖w‖≠0:=norm_ne_zero_iff.mpr (diag_nz D nd nz)
    let a:ℂ:=(‖w‖:ℂ)⁻¹
    have na:a≠0:=inv_ne_zero (Complex.ofReal_ne_zero.mpr nn)
    refine ⟨a • w,⟨z,hz,a,na,rfl⟩,?_,(through_scale na).mpr ((scaled_through D H z).mp th)⟩
    simp [a,norm_smul,inv_mul_cancel₀ nn]
  · rintro ⟨_,⟨z,hz,a,na,rfl⟩,_,th⟩
    exact ⟨z,hz,projective_norm X hz,(scaled_through D H z).mpr ((through_scale na).mp th)⟩

theorem heval_multiple (v:HExp q N m) (c:Vec m) (a:ℂ) (H:HBlocks q N) :
  HEval v (a • c) H=a*HEval v c H := by
  simp only [HEval,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem cone_support (v:HExp q (n+1) m) (c:Vec m) (X:Set (Vec n)) (D:Vec (n+1)) (nd:∀i,D i≠0)
    (h:∀H,HEval v c H=0 ↔∃z∈projectiveLocus X,‖z‖=1∧Through H z) (a:ℂ) (na:a≠0) :
    coneTranslate X D⊆HSupport v (a • scaledRecord v c D) := by
  rintro _ ⟨z,hz,b,nb,rfl⟩ H th
  rw [heval_multiple,scaled_heval,(h _).mpr ⟨z,hz,projective_norm _ hz,(scaled_through _ _ _).mpr ((through_scale nb).mp th)⟩,mul_zero]

theorem affine_ray_part (y:Vec n) : affinePart (affineRay y)=y := by
  funext i
  change ((‖(Fin.cons (α:=fun _ : Fin (n+1)=>ℂ) 1 y)‖⁻¹:ℝ) • y i : ℂ)/((‖(Fin.cons (α:=fun _ : Fin (n+1)=>ℂ) 1 y)‖⁻¹:ℝ) • (1:ℂ))=y i
  simp only [Complex.real_smul,mul_one]
  apply (div_eq_iff _).mpr
  · ring
  · exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (ray_denom y))

theorem projective_affine_closure (X:Set (Vec n)) {z:Vec (n+1)} (hz:z∈projectiveLocus X) (nz:z 0≠0) :
    affinePart z∈closure X := by
  apply closure_mono _ (mem_closure_image (affine_ct nz) hz)
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  simpa only [affine_ray_part] using hy

theorem cone_affine_closure (X:Set (Vec n)) (D:Vec (n+1)) {z:Vec (n+1)} (hz:z∈coneTranslate X D)
    (nz:z 0≠0) : affinePart z∈closure (diagAffine D '' X) := by
  obtain ⟨w,hw,b,nb,rfl⟩:=hz
  change b*(D 0*w 0)≠0 at nz
  have n:=right_ne_zero_of_mul nz
  have ct:Continuous (diagAffine D):=by unfold diagAffine;fun_prop
  have h:=mem_closure_image ct.continuousAt (projective_affine_closure X hw (right_ne_zero_of_mul n))
  convert h using 1
  ext i
  change b*(D i.succ*w i.succ)/(b*(D 0*w 0))=D i.succ*(w i.succ / w 0)/D 0
  field_simp [nb,left_ne_zero_of_mul n,right_ne_zero_of_mul n]
end EAC.ResultI.Return14
end
