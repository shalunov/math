import IUTailTurbulenceMotionCoreStock

/-! Local orbit closures on a product of finite metric spaces. -/
namespace InvariantsUniversality.ProductsAndOrbit931

open Set Function Topology Filter PiNat
open MarkedFreeze.TailTurbulence BorelCategory

universe u v w t
variable {Z : ℕ → Type u} [∀ n, Fintype (Z n)] [∀ n, MetricSpace (Z n)]
variable {G : Type w} [Group G] [TopologicalSpace G] [MulAction G (∀ n, Z n)]

private theorem cylinder_inside {x : ∀ n, Z n} {U : Set (∀ n, Z n)} (o : IsOpen U) (h : x ∈ U) :
    ∃ k, cylinder x k ⊆ U := by
  obtain ⟨_, ⟨z, k, rfl⟩, hx, sub⟩ :=
    (isTopologicalBasis_cylinders Z).exists_subset_of_mem_open h o
  exact ⟨k, (mem_cylinder_iff_eq.mp hx).symm ▸ sub⟩

/-- A small group neighborhood allows arbitrary single-coordinate changes
sufficiently far out, in finitely many steps fixing the other coordinates. -/
abbrev FiniteMoves (G : Type w) [Group G] [TopologicalSpace G]
    (Z : ℕ → Type u) [MulAction G (∀ n, Z n)] : Prop :=
  ∀ W ∈ 𝓝 (1 : G), ∃ N : ℕ, ∀ n ≥ N, ∀ x : ∀ i, Z i, ∀ z : Z n,
    Relation.ReflTransGen (fun a b : (∀ i, Z i) =>
      (∀ j, j ≠ n → a j = b j) ∧ ∃ g ∈ W, g • a = b) x (update x n z)

/-- If a closed set is preserved locally by small moves, each of its points
in that window is interior. Intermediate points stay in the original cylinder. -/
private theorem local_interior (moves : FiniteMoves G Z) {F U : Set (∀ n, Z n)}
    (cl : IsClosed F) (o : IsOpen U) {W : Set G} (hw : W ∈ 𝓝 (1 : G))
    (step : ∀ a ∈ U, a ∈ F → ∀ g ∈ W, g • a ∈ F)
    {x : ∀ n, Z n} (hx : x ∈ U) (start : x ∈ F) : x ∈ interior F := by
  obtain ⟨l, inside⟩ := cylinder_inside o hx
  obtain ⟨N, can⟩ := moves W hw
  let m := max l N
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((isOpen_cylinder Z x m).mem_nhds (self_mem_cylinder _ _)) ?_)
  intro y hy
  have progress (k : ℕ) (mk : m ≤ k) : (cylinder y k ∩ F).Nonempty := by
    induction k, mk using Nat.le_induction with
    | base => exact ⟨x, (mem_cylinder_comm _ _ _).mp hy, start⟩
    | succ k mk ih =>
      obtain ⟨a, ha, haF⟩ := ih
      have sub : cylinder y k ⊆ U := by
        apply (cylinder_anti y mk).trans
        rw [mem_cylinder_iff_eq.mp hy]
        exact (cylinder_anti x (le_max_left _ _)).trans inside
      have advance (d : ∀ n, Z n)
          (path : Relation.ReflTransGen (fun a b : (∀ i, Z i) =>
            (∀ j, j ≠ k → a j = b j) ∧ ∃ g ∈ W, g • a = b) a d) :
          d ∈ cylinder y k ∩ F := by
        induction path with
        | refl => exact ⟨ha, haF⟩
        | @tail b c _ edge prev =>
          obtain ⟨same, g, hg, eq⟩ := edge
          refine ⟨mem_cylinder_iff.mpr (fun j hj => ?_), eq ▸ step b (sub prev.1) prev.2 g hg⟩
          exact (same j hj.ne).symm.trans (mem_cylinder_iff.mp prev.1 j hj)
      have reach := advance _ (can k ((le_max_right _ _).trans mk) a (y k))
      refine ⟨_, mem_cylinder_iff.mpr ?_, reach.2⟩
      intro j hj
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | lt
      · exact update_self _ _ _
      · exact mem_cylinder_iff.mp reach.1 j lt
  apply cl.closure_eq.subset
  refine mem_closure_iff.mpr fun Q oq yq => ?_
  obtain ⟨k, sub⟩ := cylinder_inside oq yq
  obtain ⟨z, hz, hzF⟩ := progress (max k m) (le_max_right _ _)
  exact ⟨z, sub (cylinder_anti y (le_max_left _ _) hz), hzF⟩

variable [PolishSpace G] [ContinuousSMul G (∀ n, Z n)]
variable {K : Type t} [Group K] [TopologicalSpace K]
variable {Y : Type v} [TopologicalSpace Y] [MulAction K Y]

/-- The closure of the indicated subgroup orbit read on the motion core
contains an open neighborhood of every starting point in the core. -/
theorem finite_motion_window (moves : FiniteMoves G Z)
    {V : ℕ → OpenSubgroup K} {f : (∀ n, Z n) → Y} (C : MotionCore V f (G := G))
    (i : ℕ) (x : ∀ n, Z n) (hx : x ∈ C.carrier) :
    x ∈ interior (closure {y | y ∈ C.carrier ∧ sourceOrbit (V i) (f x) (f y)}) := by
  obtain ⟨U, W, ou, xu, ow, one, win⟩ := C.window i x hx
  refine local_interior moves isClosed_closure ou (ow.mem_nhds one) ?_ xu
    (subset_closure ⟨hx, (sourceOrbit (V i)).refl _⟩)
  intro a au af g gw
  refine mem_closure_iff.mpr fun Q oq hq => ?_
  have ct : Continuous (fun b : ∀ n, Z n => g • b) := continuous_const.smul continuous_id
  obtain ⟨b, ⟨bu, bq⟩, bc, rel⟩ :=
    mem_closure_iff.mp af _ (ou.inter (oq.preimage ct)) ⟨au, hq⟩
  have ct' : Continuous (fun h : G => h • b) := continuous_id.smul continuous_const
  have dense := dense_of_mem_residual (inter_mem (C.orbit_visit b bc) (win b bu bc))
  obtain ⟨h, ⟨hw, hq'⟩, hc, move⟩ :=
    dense.inter_open_nonempty _ (ow.inter (oq.preimage ct')) ⟨g, gw, bq⟩
  exact ⟨h • b, hq', hc, (sourceOrbit (V i)).trans rel (move hw)⟩

end InvariantsUniversality.ProductsAndOrbit931
