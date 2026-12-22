module
public import WeightedNewtonTime15
public import Mathlib.Algebra.Module.Submodule.Union
@[expose] public section
noncomputable section
open Set Module
namespace EAC.ResultI.Weighted15
variable {E J:Type} [AddCommGroup E] [Module ℚ E] [Fintype J]

/-- The full maximizing face is collinear, so this is a genuine exposed
edge of the Newton polytope (collinear interior support points allowed). -/
def NewtonWall (p:J→E) (a b:J) := p a≠p b ∧ ∃w:E→ₗ[ℚ]ℚ,
    w (p b)=w (p a) ∧ (∀j,w (p j)≤w (p a)) ∧
    ∀j,w (p j)=w (p a)→∃s:ℚ,p j-p a=s • (p b-p a)

theorem detected_wall (p:J→E) (d:E→ₗ[ℚ]ℚ) (move:∃i j,d (p i)≠d (p j)) :
    ∃a b,NewtonWall p a b ∧ d (p a)<d (p b) := by
  classical
  let minor (a b j:J):E := d (p b-p a) • (p j-p a) - d (p j-p a) • (p b-p a)
  let B:Type:={u:J×J×J // minor u.1 u.2.1 u.2.2≠0}
  obtain ⟨c,avoid⟩ := Module.exists_dual_forall_apply_ne_zero (K:=ℚ)
    (fun u:B=>minor u.val.1 u.val.2.1 u.val.2.2) (fun u=>u.property)
  obtain ⟨a,b,t,ab,hit,top⟩:=exposed_breakpoint (d∘p) (c∘p) move
  let w:=c+t • d
  have ev (j:J):w (p j)=c (p j)+t*d (p j):=rfl
  have tob:w (p b)=w (p a):=hit.symm
  have diff:d (p b-p a)≠0:=by rw [map_sub,sub_ne_zero];exact ab.ne'
  refine ⟨a,b,⟨fun e=>ab.ne (congrArg d e),w,tob,top,?_⟩,ab⟩
  intro j hj
  have eqc (i:J) (h:w (p i)=w (p a)) :
      c (p i-p a) = -t*d (p i-p a) := by
    rw [map_sub,map_sub];simp only [ev] at h;linarith
  have zero:c (minor a b j)=0 := by
    dsimp only [minor]
    rw [map_sub,map_smul,map_smul,eqc j hj,eqc b tob]
    simp only [smul_eq_mul];ring
  have eqd:minor a b j=0:=by
    by_contra h
    exact (avoid ⟨(a,b,j),h⟩) zero
  have same:=sub_eq_zero.mp eqd
  refine ⟨(d (p b-p a))⁻¹*d (p j-p a),?_⟩
  rw [←smul_smul,←same,smul_smul,inv_mul_cancel₀ diff,one_smul]

def wallDirections (p:J→E):Set E:={v|∃a b,NewtonWall p a b ∧ v=p b-p a}

/-- Top tropical hypersurface wall normals span the exact direction
space of the Newton support. No polytope-connectivity, edge-list, or
precomputed fan assumption. Also covers a segment in dimension one. -/
theorem newton_wall_span (p:J→E) :
    Submodule.span ℚ (wallDirections p) = Submodule.span ℚ {v|∃a b,v=p b-p a} := by
  apply le_antisymm (Submodule.span_mono (by rintro _ ⟨a,b,_,rfl⟩;exact ⟨a,b,rfl⟩))
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,rfl⟩
  by_contra h
  obtain ⟨d,det,ann⟩:=Submodule.exists_le_ker_of_notMem h
  have mv : d (p b)≠d (p a) := by simpa only [map_sub,sub_ne_zero] using det
  obtain ⟨i,j,wall,gt⟩:=detected_wall p d ⟨b,a,mv⟩
  have he:d (p j-p i)=0:=ann (Submodule.subset_span (show p j-p i∈wallDirections p from ⟨i,j,wall,rfl⟩))
  rw [map_sub,sub_eq_zero] at he;exact gt.ne he.symm

end EAC.ResultI.Weighted15
end
