module
public import StrictRegularRowLattice15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module Metric
open scoped Classical
namespace EAC.ResultI.StrictCone.Freeze15.Rows
open Hol Return14
variable {d n:ℕ}
structure FullBlock (X:Vec (d+1)→Vec n) (x:Vec (d+1)) where
  h:ℕ
  U:Rows n n
  D:Rows n n
  I:Set (Fin n)
  enum:Fin h ≃ I
  left:U*D=1
  right:D*U=1
  complete:∀r:Row n,RegularRow X x r ↔ ∀j∉I,(r ᵥ* D) j=0

theorem full_block (X:Vec (d+1)→Vec n) (x:Vec (d+1)):Nonempty (FullBlock X x):=by
  obtain ⟨U,D,I,ud,du,cl⟩:=adapted X x
  refine ⟨⟨Fintype.card I,U,D,I,(Fintype.equivFin I).symm,ud,du,fun r=>?_⟩⟩
  simpa only [vecMul_vecMul,du,vecMul_one] using cl (r ᵥ* D)

variable {X:Vec (d+1)→Vec n} {x:Vec (d+1)}
def FullBlock.L (B:FullBlock X x):Rows B.h n:=fun i=>B.U (B.enum i).val

theorem FullBlock.rank (B:FullBlock X x):Indep B.L:=by
  intro y
  let v (j:Fin n):ℂ:=if h:j∈B.I then y (B.enum.symm ⟨j,h⟩) else 0
  have e:addMap B.U (addMap B.D v)=v:=by rw [←add_comp,B.left,add_one]
  refine ⟨addMap B.D v,funext fun i=>?_⟩
  change addMap B.U _ (B.enum i).val=_
  rw [e];simp only [v,dif_pos (B.enum i).property];exact congrArg y (B.enum.symm_apply_apply i)

theorem FullBlock.regular (B:FullBlock X x) (i:Fin B.h):RegularRow X x (B.L i):=by
  apply (B.complete _).mpr;intro j out
  have back:((B.U (B.enum i).val) ᵥ* B.D) j= (1:Rows n n) (B.enum i).val j:=
    congrFun (congrFun B.left (B.enum i).val) j
  rw [show B.L i=B.U (B.enum i).val from rfl,back,Matrix.one_apply_ne]
  exact fun eq=>out (eq ▸ (B.enum i).property)

theorem joint_complex_onBase {V:Set (Point n)} (pr:ClosedPrime (addClosure V)) (w:WeightedContact V)
    (onB:w.onBase) (v:Fin 2→ℝ) (inO:imagCenter v∈w.O):
    ∀ᶠ z in 𝓝 (center v),z 0≠0→jointPhysical w z∈addClosure V:=by
  obtain ⟨r,rp,an⟩:=physical_product_near (w.hol _ inO)
  let p:=imagCenter v
  have ht:Tendsto (fun z:Vec 3=>z 0) (𝓝 (center v)) (𝓝 (0:ℂ)):=by
    exact (boundaryInclusion_head (imagCenter v)) ▸ (continuous_apply 0).continuousAt.tendsto (x:=center v)
  have hb:Tendsto (fun z:Vec 3=>(unpack z).2) (𝓝 (center v)) (𝓝 p):=by
    convert ((unpack_an _).continuousAt.snd.tendsto) using 2;exact (congrArg Prod.snd (unpack_center v)).symm
  filter_upwards [ht.eventually (ball_mem_nhds 0 rp),hb.eventually (ball_mem_nhds p rp),hb.eventually (w.openO.mem_nhds inO)] with z tz bz bO nt
  exact base_from_real pr _ rp (fun i=>restored_pole w (fun t ht=>an t ht _ bz) i) (onB _ bO) _ tz nt

end EAC.ResultI.StrictCone.Freeze15.Rows
end
