module
public import OrdinaryDeficient16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Ordinary16
variable {n:ℕ} {X:Set (Vec n)} {W:Set (Point n)} {A:Rows 2 n}
def offWall (W:Set (Point n)) (X:Set (Vec n)) (A:Rows 2 n) (v:WeightCone n):Set (Vec n × ℝ):=
  {p|p.1∈X ∧ p.2≠0 ∧ realVector p.1+p.2 • v∈closure (RegularFlat W A)}
theorem regular_ker (A:Rows 2 n):closure (RegularFlat W A)⊆(realRows A).ker:=by
  apply closure_minimal _ ((realRows A).ker.closed_of_finiteDimensional)
  intro z hz
  exact funext fun i=>(realRows_coord ..).trans ((hz.2.self_of_nhds.mp hz.1) i)
theorem at_zero {v:WeightCone n} {x:Vec n} (h:(x,0)∈closure (offWall W X A v)):
    realVector x∈closure (RegularFlat W A):=by
  let g:=fun p:Vec n × ℝ=>realVector p.1+p.2 • v
  have ct:Continuous g:=by unfold g realVector;fun_prop
  have e:closure (offWall W X A v)⊆g ⁻¹' closure (RegularFlat W A):=closure_minimal (fun z hz=>hz.2.2) (isClosed_closure.preimage ct)
  simpa [g] using e h
theorem row_re_add (A:Rows 2 n)(x:Vec n):realRows A (realVector x)=realVector (addMap A x):=
 (rows_re A x).trans (congrArg realVector (integralRows_apply ..))
theorem isImag {u:Vec 2} (h:realVector u=0):u=imaginaryBase (fun i=>(u i).im):=by
  funext i;apply Complex.ext
  · have re:(u i).re=0:=congrFun h i;simpa [imaginaryBase] using re
  simp [imaginaryBase]

def Orbit (T:Set (Vec n)) (x:Vec n):Prop:=∃z∈T,∃c:ℂ,c≠0 ∧ x=c • z

theorem one_wall (hx:ClosedPrime X) (dim:¬AtLeast X id 3)
    (conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X) (wc:ClosedG W) (wi:Irred W)
    (no:¬OrdinarySheet W X) (A:Rows 2 n) (hi:Indep A):
    ∃D:Set (WeightCone n),IsOpen D ∧ Dense D ∧ ∃T:Set (Vec n),T.Finite ∧
    ∀v∈D,∀x∈X,x≠0→ (x,0)∈closure (offWall W X A v)→Orbit T x:=by
  classical
  by_cases dom:Dominant X (addMap A)
  · obtain ⟨T,ft,all⟩:=wall_orbits hx dim conic wc wi no A hi dom
    refine ⟨univ,isOpen_univ,dense_univ,T,ft,fun v _ x hx nx hit=>?_⟩
    have cl:=at_zero hit
    have ker:realRows A (realVector x)=0:=regular_ker A cl
    rw [row_re_add] at ker
    exact all x hx nx _ (isImag ker) cl
  rcases deficient hx dim conic A dom with ⟨s,line⟩|⟨T,ft,all⟩
  · let L:WeightCone n→ₗ[ℝ]ℝ:=(realDiv s).comp (realRows A)
    have proper:L.ker≠⊤:=by
      obtain ⟨w,nz⟩:=realDiv_ne s
      obtain ⟨v,e⟩:=real_rank A hi w
      intro top
      have a:L v=0:=show v∈L.ker from top ▸ Submodule.mem_top
      exact nz (e ▸ a)
    refine ⟨(↑L.ker:Set (WeightCone n))ᶜ,L.ker.closed_of_finiteDimensional.isOpen_compl,dense_compl_space _ proper,∅,finite_empty,fun v hv x hx nx hit=>?_⟩
    have em:offWall W X A v=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨y,t⟩ ⟨hy,tn,inc⟩
      have k:realRows A (realVector y+t • v)=0:=regular_ker A inc
      have b:=congrArg (realDiv s) k
      rw [map_add,map_smul,row_re_add,map_add,map_smul,line y hy,zero_add,map_zero] at b
      exact hv (show L v=0 from (mul_eq_zero.mp b).resolve_left tn)
    simp [em] at hit
  refine ⟨univ,isOpen_univ,dense_univ,T,ft,fun v _ x hx nx hit=>?_⟩
  have ker:realRows A (realVector x)=0:=regular_ker A (at_zero hit)
  exact all x hx ((row_re_add ..).symm.trans ker) nx

/-- One simultaneous displacement for the complete finite bank of ordinary
normals. All limit directions on the zero wall of retained off-wall
incidences belong to finitely many honest complex projective directions. -/
theorem finite_zero_wall (hx:ClosedPrime X) (dim:¬AtLeast X id 3)
    (conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X) (wc:ClosedG W) (wi:Irred W)
    (no:¬OrdinarySheet W X) (bank:Finset (Rows 2 n)) (hi:∀A∈bank,Indep A):
    ∃D:Set (WeightCone n),IsOpen D ∧ Dense D ∧ ∃T:Set (Vec n),T.Finite ∧
    ∀v∈D,∀x∈X,x≠0 → (x,0)∈closure (⋃j:bank,offWall W X j.val v) → Orbit T x:=by
  classical
  choose D op den T ft cover using (fun j:bank=>one_wall hx dim conic wc wi no j.val (hi _ j.property))
  refine ⟨⋂j,D j,isOpen_iInter_of_finite op,dense_iInter_of_isOpen op den,⋃j,T j,finite_iUnion ft,fun v hv x hx nx hit=>?_⟩
  rw [closure_iUnion_of_finite] at hit
  obtain ⟨j,hj⟩:=mem_iUnion.mp hit
  obtain ⟨z,hz,c,cn,e⟩:=cover j v (mem_iInter.mp hv j) x hx nx hj
  exact ⟨z,mem_iUnion.mpr ⟨j,hz⟩,c,cn,e⟩
end EAC.ResultI.StrictCone.Ordinary16
end
