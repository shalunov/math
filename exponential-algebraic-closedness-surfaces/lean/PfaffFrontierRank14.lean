module
public import PfaffLevelImage14
@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceSigns
variable {I J L : Type} {d p N : ℕ}

def joint (Q : J → TConstraint I d) (g : Space p → Space d) (q : I → ℝ) (f : L → J)
    (v : Space p) (i : L) := ((Q (f i)).instanceAt q).integral (g v)

theorem joint_smooth [Fintype L] (Q : J → TConstraint I d) (g : Space p → Space d)
    (q : I → ℝ) (f : L → J) {v} (h : ContDiffAt ℝ N g v) :
    ContDiffAt ℝ N (joint Q g q f) v :=
  contDiffAt_pi.mpr fun i => (integral_smooth _ N).contDiffAt.comp v h

theorem joint_rank [Fintype L] (Q : J → TConstraint I d) (g : Space p → Space d)
    (q : I → ℝ) (f : L → J) {v} (h : DifferentiableAt ℝ g v) :
    linearRank (fderiv ℝ (joint Q g q f) v) = TrueRank Q g q f v := by
  classical
  let U := joint Q g q f
  have hu : DifferentiableAt ℝ U v := differentiableAt_pi.mpr fun i =>
    ((integral_smooth ((Q (f i)).instanceAt q) 1).differentiable (by simp) _).comp v h
  let T := (fderiv ℝ U v).toLinearMap
  let M := LinearMap.toMatrix' T
  have eq : M.row = fun i => SurfaceSigns.part (((Q (f i)).instanceAt q).integral ∘ g) v := by
    funext i k
    change LinearMap.toMatrix' T i k = _
    rw [LinearMap.toMatrix'_apply,SurfaceSigns.part,show (((Q (f i)).instanceAt q).integral ∘ g)=(fun x=>U x i) from rfl,fderiv_apply hu i]
    rfl
  change Module.finrank ℝ T.range=_
  rw [←Matrix.toLin'_toMatrix' T,Matrix.toLin'_apply',←Matrix.rank]
  change M.rank=_
  rw [Matrix.rank_eq_finrank_span_row,eq];rfl

theorem Patch.joint_rank_same {Q:J→TConstraint I d} (a:Patch I J d N Q) (hn:0<N)
    (q:I→ℝ) {v w} (hv:v∈a.dom q) (hw:w∈a.dom q) [Fintype L] (f:L→J) :
    linearRank (fderiv ℝ (joint Q (a.map q) q f) v) =
    linearRank (fderiv ℝ (joint Q (a.map q) q f) w) := by
  have pos : (N:WithTop ℕ∞) ≠ 0 := by exact_mod_cast hn.ne'
  rw [joint_rank _ _ _ _ ((a.sm _ _ hv).differentiableAt pos),
      joint_rank _ _ _ _ ((a.sm _ _ hw).differentiableAt pos),a.ranks q v hv w hw f]

theorem Patch.level {Q:J→TConstraint I d} (a:Patch I J d N Q) (hn:0<N)
    (q:I→ℝ) {v} (hv:v∈a.dom q) [Fintype L] (f:L→J) :
    Nonempty (LevelCoordinates N (joint Q (a.map q) q f) v) := by
  apply real_level_chart hn (joint_smooth _ _ _ _ (a.sm _ _ hv))
  filter_upwards [(a.op q).mem_nhds hv] with w hw
  exact (a.joint_rank_same hn q hw hv f).le

/-- Every proper output subspace lacks a coordinate direction; that coordinate
is determined by all the others on each translate of the subspace. -/
theorem missing_axis {n:ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    (T:E→ₗ[ℝ] Space n) (h:¬Function.Surjective T) :
    ∃ j:Fin n, ∀z:E,(∀k:Fin n,k≠j→T z k=0)→T z j=0 := by
  classical
  by_contra! no
  choose w h0 hne using no
  apply h
  intro y
  refine ⟨∑j,(y j/T (w j) j) • w j,?_⟩
  ext k
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · field_simp [hne k]
  · intro j _ h;rw [h0 j k (Ne.symm h),mul_zero]
  · simp

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Strata14
end
