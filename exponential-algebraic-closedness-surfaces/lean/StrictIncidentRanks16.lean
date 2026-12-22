module
public import StrictUniformTangentCut16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.Tropical.Cell
variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem segment_ray (P:Cell E) {x y:E} (cx:x∈P.carrier) (cy:y∈P.carrier):
    ∀ᶠ t:ℝ in 𝓝[>] 0,x+t•(y-x)∈P.carrier:=by
  apply P.ray cx
  · convert P.S.sub_mem cy.1 cx.1 using 1 <;> abel
  intro k active
  have eq:y-x=(y-P.o)-(x-P.o):=by abel
  rw [eq,map_sub,active];exact sub_nonpos.mpr (cy.2 k)

theorem center_mem (P:Cell E):P.o∈P.carrier:=by
  exact ⟨by simp,fun k=>by simpa using (P.pos k).le⟩

/-- A cell meeting a locally linear support at ANY boundary point has its
whole direction space tangent there; no relative interior convention or
subdivision of cells can hide a collapsed cone at a regular center. -/
theorem directions_in_local (P:Cell E) (A:E→L[ℝ] F) (z:E) (hz:z∈P.carrier)
    (germ:∀ᶠy in 𝓝 z,y∈P.carrier→A y=0):P.S≤A.ker:=by
  have cz:A z=0:=germ.self_of_nhds hz
  have all (y:E) (cy:y∈P.carrier):A y=0:=by
    have cont:Continuous (fun t:ℝ=>z+t•(y-z)):=continuous_const.add (continuous_id.smul continuous_const)
    have lim:Tendsto (fun t:ℝ=>z+t•(y-z)) (𝓝[>] 0) (𝓝 z):=by
      simpa using (cont.continuousAt (x:=0)).tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    obtain ⟨t,⟨cyt,gt⟩,tp⟩:=(((P.segment_ray hz cy).and (lim.eventually germ)).and self_mem_nhdsWithin).exists
    have zero:=gt cyt
    rw [map_add,map_smul,map_sub,cz,zero_add,sub_zero] at zero
    exact (smul_eq_zero.mp zero).resolve_left (show t≠0 from ne_of_gt tp)
  intro v hv
  have hit:=P.ray P.center_mem hv (by
    intro k act;have a:P.a k (P.o-P.o)=P.b k:=act
    simp only [sub_self,map_zero] at a;exact ((P.pos k).ne' a.symm).elim)
  obtain ⟨t,tv,tp⟩:=(hit.and self_mem_nhdsWithin).exists
  have zero:=all _ tv;rw [map_add,map_smul,all _ P.center_mem,zero_add] at zero
  exact (smul_eq_zero.mp zero).resolve_left (show t≠0 from ne_of_gt tp)
end EAC.Tropical.Cell
namespace EAC.ResultI.StrictCone.FlatSlice16
variable {n:ℕ} {I:Type} [Finite I] {W:Set (Point n)}
theorem retained_from_regular (P:I→Tropical.Cell (WeightCone n)) (A:Rows 2 n)
    (N:WeightCone n→L[ℝ](realRows A).ker)
    (nr:∀x:(realRows A).ker,N x.val=x)
    (support:∀z,z∈Trop W ↔ ∃i,z∈(P i).carrier):
    closure (RegularFlat W A) ⊆ Tropical.retained P N:=by
  apply closure_minimal _ (Tropical.closed_retained P N)
  intro z rz
  obtain ⟨i,ic⟩:=(support _).mp rz.1
  have kv:∀ᶠy in 𝓝 z,y∈(P i).carrier → realRows A y=0:=by
    filter_upwards [rz.2] with y g hy
    exact (in_kernel_iff _ _).mpr (g.mp ((support _).mpr ⟨i,hy⟩))
  have sub:=(P i).directions_in_local (realRows A).toContinuousLinearMap z ic kv
  refine ⟨i,fun v vc vn=>?_,ic⟩
  let x:(realRows A).ker:=⟨v,sub vc⟩
  have eq:=nr x;rw [show N x.val=0 from vn] at eq
  exact congrArg Subtype.val eq.symm
end EAC.ResultI.StrictCone.FlatSlice16
end
