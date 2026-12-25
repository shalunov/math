module
public import IU1183AtomlessBoundaries
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000


private theorem row_control {A : Type u} [MetricSpace A]
    (U : Set (Set A)) (ho : ∀ V ∈ U, IsOpen V) (hc : ⋃₀ U = univ) :
    ∃ R : Set (A × A), (∀ a, R ∈ 𝓝 (a,a)) ∧ ∀ a, ∃ V ∈ U, ∀ b, (a,b) ∈ R → b ∈ V := by
  let sizes (a : A) := {r : ℝ | r ≤ 1 ∧ ∃ V ∈ U, ball a r ⊆ V}
  have bd (a) : BddAbove (sizes a) := ⟨1,fun _ hr => hr.1⟩
  have local_size (a : A) : ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball a r, r ∈ sizes y := by
    obtain ⟨V,hV,ha⟩ := mem_sUnion.mp (show a ∈ ⋃₀ U by rw [hc]; exact mem_univ _)
    obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp ((ho V hV).mem_nhds ha)
    let r := min 1 (ε/2)
    have half : r ≤ ε/2 := min_le_right _ _
    refine ⟨r,lt_min zero_lt_one (half_pos hε),fun y hy => ⟨min_le_left _ _,V,hV,?_⟩⟩
    intro z hz
    exact sub (mem_ball.mpr ((dist_triangle z y a).trans_lt
      ((add_lt_add (mem_ball.mp hz) (mem_ball.mp hy)).trans_le (by linarith))))
  let R := {p : A × A | dist p.1 p.2 < sSup (sizes p.1) / 2}
  refine ⟨R,fun a => ?_,fun a => ?_⟩
  · obtain ⟨r,hr,loc⟩ := local_size a
    have hn : {p : A × A | dist p.1 p.2 < r / 2} ∈ 𝓝 (a,a) :=
      (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).mem_nhds
        (show dist a a < r / 2 by rw [dist_self]; exact half_pos hr)
    filter_upwards [hn,continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds a hr)]
      with p hp hy
    exact lt_of_lt_of_le hp (div_le_div_of_nonneg_right
      (le_csSup (bd p.1) (loc p.1 hy)) (by norm_num))
  · obtain ⟨r,hr,loc⟩ := local_size a
    have hs := loc a (mem_ball_self hr)
    have pos := hr.trans_le (le_csSup (bd a) hs)
    obtain ⟨s,⟨_,V,hV,sub⟩,lt⟩ := exists_lt_of_lt_csSup
      (show (sizes a).Nonempty from ⟨r,hs⟩) (half_lt_self pos)
    exact ⟨V,hV,fun b hb => sub (mem_ball'.mpr (lt_trans hb lt))⟩

/-- Toruńczyk 1.5 (bi) in open-cover form on the literal projection.
The approximating map here is itself a homeomorphism. Each full inverse
image over a member of W goes into a single member of U. -/
theorem ControlledCollapse.bing_cover {Y : Type u} [TopologicalSpace Y]
    (h : ControlledCollapse.{w} Y) :
    let A := Y × MetricCone (BoundaryHilbert Y)
    ∀ U : Set (Set A), (∀ V ∈ U, IsOpen V) → ⋃₀ U = univ →
    ∀ B : Set (Set Y), (∀ V ∈ B, IsOpen V) → ⋃₀ B = univ →
    ∃ (W : Set (Set Y)) (f : A ≃ₜ A), (∀ V ∈ W, IsOpen V) ∧ ⋃₀ W = univ ∧
      (∀ z : A, ∃ V ∈ B, z.1 ∈ V ∧ (f z).1 ∈ V) ∧
      ∀ V ∈ W, ∃ T ∈ U, f '' (Prod.fst ⁻¹' V) ⊆ T := by
  let : IsCompletelyMetrizableSpace Y := h.1.1.2.1
  let := upgradeIsCompletelyMetrizable Y
  intro A U ho hu B hb hc
  obtain ⟨R,dr,row⟩ := row_control U ho hu
  obtain ⟨f,ctrl,small⟩ := h.projection_shrinks.2 R dr (share B) (share_diag B hb hc)
  choose P n d using small
  let W (y : Y) := interior (P y)
  have ym (y : Y) : y ∈ W y := mem_interior_iff_mem_nhds.mpr (n y)
  refine ⟨range W,f,?_,?_,ctrl,?_⟩
  · rintro _ ⟨y,rfl⟩
    exact isOpen_interior
  · exact eq_univ_of_forall fun y => mem_sUnion.mpr ⟨W y,mem_range_self _,ym y⟩
  · rintro _ ⟨y,rfl⟩
    let a : A := (y,coneVertex _)
    obtain ⟨T,ht,sub⟩ := row (f a)
    refine ⟨T,ht,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact sub _ (d y a p (interior_subset (ym y)) (interior_subset hp))

#check ControlledCollapse.bing_cover
#print axioms row_control
#print axioms ControlledCollapse.bing_cover
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

