module
public import PfaffCurveCut14
public import JointSmooth14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.Capture14
variable {I J : Type} {b : Bool}

def tangentTest (e : Bool) (X Y : (I→ℝ)→ℝ→ℝ) x t :=
  form e (X x t) (Y x t) (deriv (X x) t) (deriv (Y x) t)=0

theorem tangentForm (e : Bool) {X Y : (I→ℝ)→ℝ→ℝ} (hX : MapR b X) (hY : MapR b Y) :
    Uniform.Test b (tangentTest e X Y) := by
  let f (x : I→ℝ) (t : ℝ) : Space 4 := ![X x t,Y x t,deriv (X x) t,deriv (Y x) t]
  have hf : Curve b f := by
    intro j;fin_cases j
    · exact hX
    · exact hY
    · exact hX.derive
    · exact hY.derive
  intro α U x t hx ht
  apply Ruled.plug_curve hf hx ht (fun _ w => form e (w 0) (w 1) (w 2) (w 3)=0)
  let w := freshV b U 4
  cases e
  · exact Uniform.eq (Uniform.sub (Ruled.mul_term (Ruled.add_term (Uniform.c 1) (Trace14.pow_term (w 0) 2)) (w 3)) (w 2)) (Uniform.c 0)
  exact Uniform.eq (Uniform.sub (w 3) (Ruled.mul_term (w 1) (w 2))) (Uniform.c 0)

theorem lift_split {P Q : (I→ℝ)→ℝ→Prop} {x t} (sp : Split P x t)
    (eq : ∀ᶠz in 𝓝 t,P x z ↔ Q x z) : Split Q x t := by
  rcases sp with h|h
  · apply Or.inl <| mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [eq,mem_interior_iff_mem_nhds.mp h] with z e p;exact e.mp p
  apply Or.inr <| mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [eq,mem_interior_iff_mem_nhds.mp h] with z e p;exact fun q=>p (e.mpr q)

/-- Entirely unconditional when b=false: the true multivariate atom graph
curves are pulled back along arbitrary *definable* parametric witnesses, not
merely polynomial paths. The primitive derivatives themselves contain exp,
but their vanishing is controlled by a semialgebraic predicate. -/
theorem intrinsic_leaves [Fintype I] [Fintype J] (u : Scalar b) (E : J→Bool)
    {X Y : J→(I→ℝ)→ℝ→ℝ} (hx : ∀j,MapR b (X j)) (hy : ∀j,MapR b (Y j))
    {g : (I→ℝ)→ℝ→ℝ} (hg : MapR b g) {P : (I→ℝ)→ℝ→Prop} (hp : Uniform.Test b P) :
    ∃K,∀x, let S := {y | ∃t,unit t ∧ P x t ∧ (∀j,Y j x t=value (E j) (X j x t)) ∧ g x t=y}
           interior S=∅ → Size (·∈S) K := by
  let F (j : J) (x : I→ℝ) (t : ℝ) := level (E j) (X j x t) (Y j x t)
  have each (j : J) : Away (fun x t => DifferentiableAt ℝ (F j x) t ∧ Split (Flat (F j)) x t) := by
    obtain ⟨K,H⟩ := (FibreJoint14.away_near ((regular u (hx j)).both (regular u (hy j)))).both
      (cuts u (tangentForm (E j) (hx j) (hy j)))
    refine ⟨K,fun x=>?_⟩
    obtain ⟨s,hs,he⟩ := H x
    refine ⟨s,hs,fun t ht=>?_⟩
    obtain ⟨reg,fp⟩ := he t ht
    have derEq (z) (rr : DifferentiableAt ℝ (X j x) z ∧ DifferentiableAt ℝ (Y j x) z) :=
      level_deriv (E j) rr.1.hasDerivAt rr.2.hasDerivAt
    refine ⟨(derEq _ reg.self_of_nhds).differentiableAt,lift_split fp ?_⟩
    filter_upwards [reg] with z rr
    change form _ _ _ _ _ = 0 ↔ deriv (F j x) z = 0
    rw [(derEq z rr).deriv]
    simp [scale_ne]
  have good : Away (GoodCurve g F) := by
    obtain ⟨K,H⟩ := (regular u hg).both (Away.all each)
    refine ⟨K,fun x=>?_⟩
    obtain ⟨s,hs,he⟩ := H x
    exact ⟨s,hs,fun t ht=>⟨(he t ht).1.continuousAt,(he t ht).2⟩⟩
  obtain ⟨K,H⟩ := projected_curve u hp good
  refine ⟨K,fun x=>?_⟩
  simpa only [curveHits,F,level_zero] using H x
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
