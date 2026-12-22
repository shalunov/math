module
public import OrdinaryVectorBalance16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
variable {d:ℕ}
def rowMap (a:Row d):Cut d:=∑i,(a i:ℝ) • (LinearMap.proj i : (Fin d→ℝ)→ₗ[ℝ]ℝ)
theorem rowMap_at (a:Row d) (x:WeightCone d):rowMap a x=wt a x:=by simp [rowMap,wt,LinearMap.sum_apply]
/-- The actual integral transverse clock can always be chosen for a real
(not necessarily rational) facet hyperplane. -/
theorem positive_transverse {f:Cut d}(fn:f≠0):∃r:Fin d→ℕ,f (direction r)≠0:=by
  by_contra! no
  apply fn;ext i
  have eq:direction (Pi.single i 1)=Pi.single i (1:ℝ):=by ext j;by_cases ji:j=i <;> simp [direction,Pi.single_apply,ji]
  have k:=no (Pi.single i 1)
  rw [eq] at k;simpa using k

/-- Every relatively open facet patch contains genuine base representatives
admitting simultaneous generic scalar samples to the two sides along the
prescribed integer transverse clock. -/
theorem mobile_on_wall (f:Cut d) (u:WeightCone d) (tr:f u≠0):
    Dense {x:f.ker|mobile x.val u}:=by
  let I:={a:Row d//a≠0 ∧ wt a u=0}
  let F:=fun a:I=>(rowMap a.val).comp f.ker.subtype
  have nz (a:I):F a≠0:=by
    intro zero
    obtain ⟨i,ne⟩:∃i,a.val i≠0:=by by_contra! h;exact a.2.1 (funext h)
    let Y:WeightCone d:=Pi.single i 1
    let v:=Y-(f Y/f u) • u
    have vf:v∈f.ker:=by change f v=0; simp [v,tr]
    have low:=LinearMap.congr_fun zero ⟨v,vf⟩
    change rowMap a.val v=0 at low
    have u0:rowMap a.val u=0:=(rowMap_at _ _).trans a.2.2
    rw [show rowMap a.val v=rowMap a.val Y-(f Y/f u)*rowMap a.val u by simp [v,smul_eq_mul],u0,mul_zero,sub_zero,rowMap_at] at low
    apply ne;exact_mod_cast (show (a.val i:ℝ)=0 by simpa [Y,wt,Pi.single_apply,mul_ite] using low)
  have den (a:I):Dense (((F a).ker:Set f.ker)ᶜ):=by
    rw [← interior_eq_empty_iff_dense_compl];apply not_nonempty_iff_eq_empty.mp
    exact fun ne=>nz a ((LinearMap.ker_eq_top).mp ((F a).ker.eq_top_of_nonempty_interior' ne))
  apply (dense_iInter_of_isOpen (fun a:I=>(F a).ker.closed_of_finiteDimensional.isOpen_compl) den).mono
  intro x hx a an za bad
  let j:I:=⟨a,an,bad⟩
  apply mem_iInter.mp hx j
  exact (rowMap_at a x.val).trans za

theorem wall_sample (f:Cut d) (u:WeightCone d) (tr:f u≠0) {G:Set f.ker} (op:IsOpen G) (ne:G.Nonempty):
    ∃o:f.ker,o∈G ∧ mobile o.val u:=by
  obtain ⟨o,g,m⟩:=(mobile_on_wall f u tr).inter_open_nonempty G op ne
  exact ⟨o,g,m⟩
end EAC.ResultI.StrictCone.Newton16
end
