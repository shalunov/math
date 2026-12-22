module
public import StrictActualContactSheet15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Freeze15
open Hol Return14
variable {n h:ℕ} {V:Set (Point n)} {J:Type} [Fintype J]
def unpack {d:ℕ} (z:Vec (d+1)):ℂ×Vec d:=(z 0,fun i=>z i.succ)
theorem unpack_an {d:ℕ} (z:Vec (d+1)):AnalyticAt ℂ unpack z:=by
  apply AnalyticAt.prod
  · exact (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (d+1)=>ℂ) 0).analyticAt _
  · exact AnalyticAt.pi fun i=>(ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (d+1)=>ℂ) i.succ).analyticAt _
@[simp] theorem unpack_center {d:ℕ} (v:Fin d→ℝ):unpack (center v)=(0,imagCenter v):=by
  apply Prod.ext
  · exact boundaryInclusion_head _
  · exact funext (boundaryInclusion_tail _)
def jointPhysical (w:WeightedContact V) (z:Vec 3):Vec n:=restored w (unpack z).1 (unpack z).2

theorem joint_poles (w:WeightedContact V) (v:Fin 2→ℝ) (inO:imagCenter v∈w.O) (i:Fin n):
    FinitePole (fun z=>jointPhysical w z i) (center v):=by
  have an:AnalyticAt ℂ (fun z:Vec 3=>w.s (unpack z)) (center v):=by
    apply AnalyticAt.comp (f:=unpack);rw [unpack_center];exact w.hol _ inO
    exact unpack_an _
  let Y (z:Vec 3) (j:Fin n):=w.s (unpack z) j/(z 0)^(scaleWeights w j)
  have py (j:Fin n):FinitePole (fun z=>Y z j) (center v):=by
    refine ⟨scaleWeights w j,fun z=>w.s (unpack z) j,((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) j).analyticAt _).comp an,?_⟩
    exact .of_forall (fun z nz=>by dsimp [Y];field_simp)
  have e:(fun z=>jointPhysical w z i)=(fun z=>eval (Y z) (rowPolynomial (w.H i))):=by
    funext z;rw [eval_row];rfl
  rw [e];exact FinitePole.polynomial Y py _

/-- Mixed O1 on the *unchanged* WeightedContact structure used by the
paper. No scaled-sheet witnesses, complex onBase, pole bounds or
polynomial inverse hypotheses are supplied. Only the chosen regular
rows' holomorphic extensions and the physical enlarged-base slots remain. -/
theorem freeze_contact (surf:Surface V) (w:WeightedContact V) (onB:w.onBase) (L:Rows h n) (ind:Indep L)
    (B:Set (Vec (n+h))) (factor:∀u∈B,firstBlock u∈addClosure V)
    (τ:Vec 3→CoordRing B→ₐ[ℂ]ℂ) (v:Fin 2→ℝ) (box:v∈w.box) (U:Fin h→Vec 3→ℂ)
    (an:∀j,AnalyticAt ℂ (U j) (center v))
    (physical:∀ᶠ z in 𝓝 (center v),z 0≠0→baseSlot B (τ z)=Fin.append (jointPhysical w z) (fun j=>Complex.exp (U j z)) ∧
      ∀j,U j z=lin (L j) (jointPhysical w z))
    (A Q:J→CoordRing B) (nq:∀j,Q j≠0) (c:CoordRing B) (nc:c≠0):
    ∃k:J→ℤ,∃u:J→Vec 3→ℂ,∃ᶠ b in 𝓝 v,∀ᶠ x in 𝓝 (center b),CoefficientsOn τ A Q c x k u:=by
  have inO:imagCenter v∈w.O:=w.inside v box
  apply freeze_surface_rows surf L ind B factor τ v (jointPhysical w) U (joint_poles w v inO) an physical _ A Q nq c nc
  obtain ⟨r,rp,charts⟩:=actual_contact_sheet (Pivot15.additive_prime surf.1.2.1) w onB _ inO
  have h:∀ᶠ t in 𝓝 (0:ℂ),t∈ball 0 r:=ball_mem_nhds _ rp
  apply Filter.Eventually.frequently
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht nt
  exact charts t ht nt

end EAC.ResultI.StrictCone.Freeze15
end
