module
public import WeightedWallDilation15
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15
open StrictCone (axis)
variable {n:ℕ}
def affineDiag (v:Vec n) (d:Fin n→ℝ) (x:Vec n):Vec n:=v+coordDil (fun i=>(d i:ℂ)) x
theorem affine_hasFDeriv (v:Vec n) (d:Fin n→ℝ) (x:Vec n):
   HasFDerivAt (affineDiag v d) ((coordDil (fun i=>(d i:ℂ))).restrictScalars ℝ) x:=
   (((coordDil (fun i=>(d i:ℂ))).restrictScalars ℝ).hasFDerivAt.const_add v)

theorem dz_affine_germ (v:Vec n) (d:Fin n→ℝ) (f h:Vec n→ℂ) (k b:ℂ) {x:Vec n}
    (fx:DifferentiableAt ℝ f (affineDiag v d x)) (hx:DifferentiableAt ℝ h x)
    (law:(f ∘ affineDiag v d)=ᶠ[𝓝 x] fun y=>k*h y+b) (j:Fin n):
    (d j:ℂ)*dz j f (affineDiag v d x)=k*dz j h x:=by
  let X:=coordDil (fun i=>(d i:ℂ))
  have ch:=fx.hasFDerivAt.comp x (affine_hasFDeriv v d x)
  have gh:=((hx.hasFDerivAt.const_mul k).add_const b)
  have e:=ch.unique (gh.congr_of_eventuallyEq law)
  have ax:X (axis j)=(d j:ℝ) • axis j:=coord_axis _ _
  have ia:X (Complex.I • axis j)=(d j:ℝ) • (Complex.I • axis j):=by
    rw [map_smul,ax,smul_comm]
  have e1:=congrArg (fun L:Vec n→L[ℝ]ℂ=>L (axis j)) e
  have e2:=congrArg (fun L:Vec n→L[ℝ]ℂ=>L (Complex.I • axis j)) e
  change fderiv ℝ f (affineDiag v d x) (X (axis j))=k*(fderiv ℝ h x (axis j)) at e1
  change fderiv ℝ f (affineDiag v d x) (X (Complex.I • axis j))=k*(fderiv ℝ h x (Complex.I • axis j)) at e2
  rw [ax,map_smul,Complex.real_smul] at e1
  rw [ia,map_smul,Complex.real_smul] at e2
  simp only [dz_eq, StrictCone.dZ];linear_combination e1/2-Complex.I*e2/2

theorem db_affine_germ (v:Vec n) (d:Fin n→ℝ) (f h:Vec n→ℂ) (k b:ℂ) {x:Vec n}
    (fx:DifferentiableAt ℝ f (affineDiag v d x)) (hx:DifferentiableAt ℝ h x)
    (law:(f ∘ affineDiag v d)=ᶠ[𝓝 x] fun y=>k*h y+b) (j:Fin n):
    (d j:ℂ)*db j f (affineDiag v d x)=k*db j h x:=by
  have eq:=dz_affine_germ v d (fun y=>conj (f y)) (fun y=>conj (h y)) (conj k) (conj b)
    (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp _ fx)
    (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp _ hx)
    (law.mono (fun y hy=>by simpa [Function.comp_def,map_add,map_mul] using congrArg conj hy)) j
  simpa only [map_mul,Complex.conj_ofReal,RingHomCompTriple.comp_apply, starRingEnd_self_apply, RingHom.id_apply, db] using congrArg conj eq
theorem db_contDiffAt (j:Fin n) {f:Vec n→ℂ} {x:Vec n} (sf:ContDiffAt ℝ ∞ f x):
    ContDiffAt ℝ ∞ (db j f) x:=by
  have cf:ContDiffAt ℝ ∞ (fun y=>conj (f y)) x:=Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x sf
  apply Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp
  rw [dz_wop];unfold wop
  have dirc (w:Vec n):ContDiffAt ℝ ∞ (dir w (fun y=>conj (f y))) x:=(cf.fderiv_right (by simp)).clm_apply contDiffAt_const
  exact ((dirc _).add (contDiffAt_const.mul (dirc _))).div_const _

theorem levi_affine_open (v:Vec n) (d:Fin n→ℝ) (nd:∀j,d j≠0) (f h:Vec n→ℂ) (k b:ℂ)
    {U:Set (Vec n)} (op:IsOpen U) (fs:∀x∈U,ContDiffAt ℝ ∞ f (affineDiag v d x))
    (hs:∀x∈U,ContDiffAt ℝ ∞ h x) (law:∀x∈U,f (affineDiag v d x)=k*h x+b)
    {x:Vec n} (hx:x∈U) (i j:Fin n):
    (d i:ℂ)*(d j:ℂ)*leviCoeff i j f (affineDiag v d x)=k*leviCoeff i j h x:=by
  have dj:(d j:ℂ)≠0:=by exact_mod_cast nd j
  have bar (y:Vec n)(hy:y∈U):db j f (affineDiag v d y)=(k/(d j:ℂ))*db j h y+0:=by
    have eq:=db_affine_germ v d f h k b ((fs y hy).differentiableAt (by simp)) ((hs y hy).differentiableAt (by simp))
       (Filter.mem_of_superset (op.mem_nhds hy) law) j
    field_simp [dj];linear_combination eq
  have et:=dz_affine_germ v d (db j f) (db j h) (k/(d j:ℂ)) 0
    ((db_contDiffAt j (fs x hx)).differentiableAt (by simp)) ((db_contDiffAt j (hs x hx)).differentiableAt (by simp))
    (Filter.mem_of_superset (op.mem_nhds hx) bar) i
  field_simp [dj] at et
  unfold leviCoeff;linear_combination et
end EAC.ResultI.Weighted15
end
