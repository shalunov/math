module
import all Mathlib.Algebra.MonoidAlgebra.Defs
public import StrictIncidenceRays14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {n d : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem generic_incidence_witness (Y : Set (Vec n)) (pr : ClosedPrime Y) (ω : IncRing d Y→ₐ[ℂ]ℂ) :
    ∃p∈projectiveLocus Y,Through (planeRows (fun i=>ω (incEval Y (X i)))) p := by
  let c:=IsScalarTower.toAlgHom ℂ (CoordRing Y) (IncRing d Y)
  let τ:=ω.comp c
  let y (i : Fin n):=τ (variableAt Y i)
  let W (i : Slope d n):=ω (X i)
  have hy : y∈Y := coord_place_actual Y pr τ
  refine ⟨affineRay y,subset_closure ⟨y,hy,rfl⟩,?_⟩
  suffices e : (fun i=>ω (incEval Y (X i)))=allObserved W y by rw [e]; exact affine_incidence W y
  funext i
  rw [show incEval Y (X i)=incAt Y i from aeval_X _ _]
  rcases i with i|l
  · rfl
  · simp only [incAt,Sum.elim_inr,map_sum,map_mul,allObserved]
    rfl

def toCoeff (H : HBlocks (d+1) (n+1)) : AllPlanes d n→ℂ :=
  Sum.elim (fun a=>H a.1 a.2.succ) (fun l=>-H l 0)

theorem coeff_rows (v : AllPlanes d n→ℂ) : toCoeff (planeRows v)=v := by
  funext i; rcases i with ⟨l,j⟩|l <;> simp [toCoeff,planeRows]

theorem rows_coeff (H : HBlocks (d+1) (n+1)) : planeRows (toCoeff H)=H := by
  funext l i; refine Fin.cases ?_ (fun j=>?_) i <;> simp [planeRows,toCoeff]

theorem coeff_ct : Continuous (toCoeff (d:=d) (n:=n)) := by
  apply continuous_pi
  rintro (⟨l,i⟩|l)
  · exact (continuous_apply i.succ).comp (continuous_apply l)
  · change Continuous (fun H : HBlocks (d+1) (n+1)=> -H l 0)
    fun_prop

theorem of_ray_through (H : HBlocks (d+1) (n+1)) (y : Vec n) (hit : Through H (affineRay y)) :
    toCoeff H=allObserved (fun a=>H a.1 a.2.succ) y := by
  funext i; rcases i with i|l
  · rfl
  · change -H l 0=∑i,H l i.succ * y i
    let w : Vec (n+1):=Fin.cons 1 y
    have h := hit l
    change (∑i,H l i*((‖w‖⁻¹:ℝ) • w i))=0 at h
    simp only [Complex.real_smul] at h
    have fact : (∑i,H l i*((↑‖w‖⁻¹:ℂ)*w i))=(↑‖w‖⁻¹:ℂ)*(∑i,H l i*w i) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    rw [fact] at h
    have nz : (↑‖w‖⁻¹ : ℂ)≠0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (ray_denom y))
    have sum := (mul_eq_zero.mp h).resolve_left nz
    rw [Fin.sum_univ_succ] at sum
    change H l 0*1 + ∑i,H l i.succ * y i=0 at sum
    linear_combination -sum

theorem plane_eval_ct (P : MvPolynomial (AllPlanes d n) ℂ) : Continuous (fun x=>eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (continuous_const (y:=a) : Continuous (fun _ : AllPlanes d n→ℂ=>a))
  | add P Q hp hq => simpa only [map_add,Pi.add_apply,Pi.add_def] using hp.add hq
  | mul_X P i hp => simpa only [map_mul,eval_X,Pi.mul_apply,Pi.mul_def] using hp.mul (continuous_apply i)

theorem projective_incidence_vanishing (Y : Set (Vec n)) (F : MvPolynomial (AllPlanes d n) ℂ)
    (zero : incEval Y F=0) (p : Vec (n+1)) (hp : p∈projectiveLocus Y)
    (H : HBlocks (d+1) (n+1)) (hit : Through H p) : eval (toCoeff H) F=0 := by
  obtain ⟨x,hx,lim⟩:=mem_closure_iff_seq_limit.mp hp
  choose y hy ey using hx
  obtain ⟨a,na⟩ : ∃a,p a≠0 := by
    by_contra! h
    have e : p=0 := funext h
    simpa [e] using projective_norm Y hp
  have hl := (follow_ct H a na).tendsto.comp lim
  rw [follow_at H a hit] at hl
  have he := (plane_eval_ct F).continuousAt.tendsto.comp (coeff_ct.continuousAt.tendsto.comp hl)
  apply tendsto_nhds_unique he
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_pi_nhds.mp lim a).eventually_ne na] with j live
  have through := follow_through H a (x j) live
  rw [←ey j] at through
  change 0=eval (toCoeff (follow H a (x j))) F
  rw [←ey j,of_ray_through _ _ through]
  exact ((incEval_eq_zero Y F).mp zero (y j) (hy j) _).symm
end EAC.ResultI.Return14
end
