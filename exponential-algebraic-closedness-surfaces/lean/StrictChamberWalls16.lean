module
public import StrictActualGraphCell16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.Tropical.Cell
variable {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem wall_annihilates (C:Cell F) {x:F} {k:Fin C.m} (wall:C.Wall x k)
    (g:F→L[ℝ]ℝ) (nonpos:∀y∈C.carrier,g y≤0) (gz:g x=0):
    ∀v∈C.tangent k,g v=0:=by
  have half (v:F)(hv:v∈C.tangent k):g v≤0:=by
    have ray:=C.ray wall.1 hv.1 (fun l hl=>by rw [wall.2.2 l hl];exact hv.2.le)
    obtain ⟨t,here,tp⟩:=(ray.and self_mem_nhdsWithin).exists
    have h:=nonpos _ here;rw [map_add,map_smul,smul_eq_mul,gz,zero_add] at h
    exact nonpos_of_mul_nonpos_right h (show 0<t from tp)
  intro v hv;apply le_antisymm (half v hv)
  have t:=half (-v) ⟨C.S.neg_mem hv.1,by rw [map_neg,hv.2,neg_zero]⟩
  simpa using t

theorem ray_forces_active (C:Cell F) {x:F} (cx:x∈C.carrier) (full:C.S=⊤) (g:F→L[ℝ]ℝ)
    (nonpos:∀y∈C.carrier,g y≤0) (gz:g x=0) {v:F}(pos:0<g v):
    ∃l,C.active x l:=by
  by_contra! no
  have ray:=C.ray cx (show v∈C.S by rw [full];exact Submodule.mem_top) (fun l act=>(no l act).elim)
  obtain ⟨t,here,tp⟩:=(ray.and self_mem_nhdsWithin).exists
  have h:=nonpos _ here;rw [map_add,map_smul,smul_eq_mul,gz,zero_add] at h
  exact (mul_pos (show 0<t from tp) pos).not_ge h

/-- If all active inequalities describe the same wall, irredundancy
makes that wall unique, independently of the chosen presentation. -/
theorem unique_active (C:Cell F) {x:F} {k:Fin C.m} (cx:x∈C.carrier) (act:C.active x k)
    (same:∀l,C.active x l→C.tangent l=C.tangent k):C.Wall x k:=by
  refine ⟨cx,act,fun l al=>?_⟩
  by_contra ne
  obtain ⟨v,vs,vk,vl⟩:=C.facet k
  have z:v-(x-C.o)∈C.tangent k:=⟨C.S.sub_mem vs cx.1,by rw [map_sub,vk,act,sub_self]⟩
  rw [←same l al] at z
  have le:=z.2;rw [map_sub,sub_eq_zero,al] at le
  exact (vl l ne).ne le

theorem ker_eq_of_le {a g:F→L[ℝ]ℝ}(ha:a≠0)(hg:g≠0)(inc:a.ker≤g.ker):
    a.ker=g.ker:=by
  have ex:∃v,a v≠0:=by by_contra! no;exact ha (ContinuousLinearMap.ext no)
  obtain ⟨v,avn⟩:=ex
  have form (z:F):g z=(a z/a v)*g v:=by
    have ker:z-(a z/a v)•v∈a.ker:=by change a _=0;rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ avn,sub_self]
    have eq:=inc ker;change g _=0 at eq;rwa [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at eq
  have gv:g v≠0:=by intro dead;apply hg;ext z;rw [form z,dead,mul_zero];rfl
  apply le_antisymm inc
  intro z hz;change a z=0;change g z=0 at hz
  rw [form z,mul_eq_zero,div_eq_zero_iff] at hz;tauto

theorem nz_facet (C:Cell F)(k:Fin C.m):C.a k≠0:=by
  obtain ⟨v,vs,eq,_⟩:=C.facet k
  intro z;rw [z,ContinuousLinearMap.zero_apply] at eq;exact (C.pos k).ne eq
end EAC.Tropical.Cell
end
