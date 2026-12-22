module
public import StrictChowSupport14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Return14
variable {n a e : ℕ} {V : Set (Point n)} {R : Point n→Prop}

/-- Near a point in a coordinate window, an open sheet and a continuous
coordinate map send every relative interior point of the box to a relative
interior point of the actual window. In particular this is relative to all V,
not the topology of a lower-dimensional incidence slice. -/
theorem interior_pullback {T E : Type} [TopologicalSpace T] [TopologicalSpace E]
    {V U : Set T} {B : Set E} {c : T→E} {x : T}
    (hu : U∈𝓝[V] x) (hc : ContinuousWithinAt c V x) (hi : c x∈interior B) :
    V ∩ U ∩ c ⁻¹' B ∈ 𝓝[V] x :=
  inter_mem (inter_mem self_mem_nhdsWithin hu) (hc (mem_interior_iff_mem_nhds.mp hi))

theorem upper_frontier {T E : Type} [TopologicalSpace T] [PseudoMetricSpace E]
    (K : ℕ→Set T) (c : ℕ→T→E) (V : Set T) (B S : Set E)
    (upper : UpperSupport K c S) (box : ∀j,∀x∈K j,c j x∈B)
    (inside : ∀j,∀x∈K j,c j x∈interior B→K j∈𝓝[V] x) :
    UpperSupport (fun j=>{x | x∈K j ∧ K j∉𝓝[V] x}) c (S ∩ frontier B) := by
  intro j jt x mem v lim
  refine ⟨upper j jt x (fun i=>(mem i).1) v lim,isClosed_frontier.mem_of_tendsto lim ?_⟩
  exact .of_forall fun i=>⟨subset_closure (box _ _ (mem i).1),fun hi=>(mem i).2 (inside _ _ (mem i).1 hi)⟩

abbrev ProductCoords (a e : ℕ) := Vec e × Vec a × Vec e
def transverseDefect (γ : Vec e→Vec a) (j : Vec a × Vec e→L[ℂ] Vec n) (y : ProductCoords a e) : Vec n :=
  j (y.2.1-γ y.1,y.2.2-y.1)

theorem transverse_zero (γ : Vec e→Vec a) (j : Vec a × Vec e→L[ℂ] Vec n) (inj : Function.Injective j)
    {y : ProductCoords a e} (plane : y.2.2=0) (zero : transverseDefect γ j y=0) :
    y=(0,γ 0,0) := by
  have eq := inj (zero.trans j.map_zero.symm)
  have u := congrArg Prod.fst eq
  have w := congrArg Prod.snd eq
  change y.2.1-γ y.1=0 at u
  change y.2.2-y.1=0 at w
  have x := (sub_eq_zero.mp w).symm.trans plane
  exact Prod.ext x (Prod.ext ((sub_eq_zero.mp u).trans (congrArg γ x)) plane)

/-- Actual compact sets on the variety, with local holomorphic equations
testing the exponential graph. No boundary separation or genuine zero
is specified in these data. -/
structure Frame (V : Set (Point n)) (R : Point n→Prop) (E : Type) where
  K : ℕ→Set (Point n)
  center : ℕ→Point n
  coord : ℕ→Point n→E
  D : ℕ→Point n→Vec n
  compact : ∀j,IsCompact (K j)
  sub : ∀j,K j ⊆ V
  mem : ∀j,center j ∈ K j
  good : ∀j,∀x∈K j,R x
  zero : ∀j,∀x∈K j,D j x=0 ↔ x=graph x.1
  cont : ∀j,ContinuousOn (D j) (K j)
  hol : ∀j,∀x∈K j,∀ᶠ z in 𝓝 x,DifferentiableAt ℂ (D j) z

/-- A transverse flat support at a limiting meeting produces the actual
Window, allowing an arbitrary nonreduced limiting cycle. Includes all
boundaries (parameter and spatial), not only the normal-coordinate edge. -/
theorem window_of_transverse (F : Frame V R (ProductCoords a e)) (B : Set (ProductCoords a e))
    (γ : Vec e→Vec a) (ct : Continuous γ) (pack : Vec a × Vec e→L[ℂ] Vec n)
    (inj : Function.Injective pack) (compact : IsCompact B) (core : (0,γ 0,0)∈interior B)
    (bound : ∀j,∀x∈F.K j,F.coord j x∈B)
    (inside : ∀j,∀x∈F.K j,F.coord j x∈interior B→F.K j∈𝓝[V] x)
    (flat : UpperSupport F.K F.coord {y | y.2.2=0})
    (target : Tendsto (fun j=>F.coord j (F.center j)) atTop (𝓝 (0,γ 0,0)))
    (uniform : ∀ε:ℝ,0<ε→∀ᶠ j in atTop,∀x∈F.K j,‖F.D j x-transverseDefect γ pack (F.coord j x)‖<ε) :
    Nonempty (Window V R) := by
  have cc : Continuous (transverseDefect γ pack) := by unfold transverseDefect; fun_prop
  apply window_of_compact_return F.K F.center F.coord B _ F.D (transverseDefect γ pack) compact cc.continuousOn
    F.compact F.sub F.mem F.good F.zero F.cont F.hol bound (upper_frontier F.K F.coord V B _ flat bound inside) _ _ uniform
  · intro y hy h zero
    exact h.2.2 ((transverse_zero γ pack inj h.1 zero) ▸ core)
  · have z : transverseDefect γ pack (0,γ 0,0)=0 := by
      simp only [transverseDefect,sub_self]
      exact pack.map_zero
    exact z ▸ (cc.continuousAt.tendsto.comp target)
end EAC.ResultI.Return14
end
