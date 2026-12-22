module
public import StrictRootBank14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {X : Set (Vec n)} {A : Rows 2 n}

theorem prime_usual_closed (hx : ClosedPrime X) : IsClosed X := by
  apply closure_subset_iff_isClosed.mp
  intro x inCl
  apply hx.2.1
  intro f hf he
  obtain ⟨P,hP⟩ := as_polynomial hf
  rw [hP]
  have c : Continuous (fun z => MvPolynomial.eval z P) :=
    continuous_iff_continuousAt.mpr fun z => (polynomial_analytic P z).continuousAt
  exact closure_minimal (t := {z | MvPolynomial.eval z P = 0})
    (fun z hz => (hP _).symm.trans (he z hz)) (isClosed_eq c continuous_const) inCl

/-- Among finitely many candidate analytic tuples covering actual points
over a connected open base, one tuple is an actual inverse branch across
the whole base. The selection uses Euclidean density proved from the
algebraic dominance, not an assumed generic-smoothness theorem. -/
theorem select_genuine_branch {J : Type} [Finite J] (hx : ClosedPrime X)
    (dom : Dominant X (addMap A)) {B : Set (Vec 2)} (op : IsOpen B) (co : IsPreconnected B)
    (bn : B.Nonempty) (s : J → Vec 2 → Vec n)
    (analytic : ∀ i, AnalyticOnNhd ℂ (s i) B)
    (distinct : ∀ y ∈ B, Function.Injective (fun i => s i y))
    (cover : ∀ x ∈ X, addMap A x ∈ B → ∃ i, s i (addMap A x) = x) :
    ∃ i, BranchOver X A B (s i) := by
  classical
  have : Nonempty B := bn.to_subtype
  have : BaireSpace B := op.baireSpace
  let F := integralRows A
  let Z (i : J) := {y : B | s i y.val ∈ X ∧ F (s i y.val) = y.val}
  have cl (i : J) : IsClosed (Z i) := by
    have ct : Continuous (fun y : B => s i y.val) := continuousOn_iff_continuous_domRestrict.mp (analytic i).continuousOn
    exact ((prime_usual_closed hx).preimage ct).inter
      (isClosed_eq (F.toContinuousLinearMap.continuous.comp ct) continuous_subtype_val)
  have dense : Dense ((Subtype.val : B → Vec 2) ⁻¹' (addMap A '' X)) :=
    (dense_additive_projection hx A dom).preimage op.isOpenMap_subtype_val
  have sup : (⋃ i, Z i) = univ := by
    rw [← (isClosed_iUnion_of_finite cl).closure_eq]
    apply Dense.closure_eq (dense.mono ?_)
    intro y hy
    obtain ⟨x,hx,hxy⟩ := hy
    obtain ⟨i,he⟩ := cover x hx (hxy ▸ y.2)
    exact mem_iUnion.mpr ⟨i,by simpa [Z,← hxy,he,F] using (show x ∈ X ∧ addMap A x = addMap A x from ⟨hx,rfl⟩)⟩
  obtain ⟨i,t,ht⟩ := nonempty_interior_of_iUnion_of_closed cl sup
  have ins : t.val ∈ (Subtype.val '' interior (Z i) : Set (Vec 2)) := ⟨t,ht,rfl⟩
  have ev : ∀ᶠ y in 𝓝 t.val, s i y ∈ X ∧ F (s i y) = y := by
    filter_upwards [(op.isOpenMap_subtype_val _ isOpen_interior).mem_nhds ins] with y hy
    obtain ⟨v,hv,rfl⟩ := hy
    exact (show v ∈ Z i from interior_subset hv)
  have actual (y : Vec 2) (hy : y ∈ B) : s i y ∈ X ∧ F (s i y) = y := by
    constructor
    · apply hx.2.1
      intro f pf vanish
      obtain ⟨P,hP⟩ := as_polynomial pf
      have an : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (s i z) P) B :=
        fun z hz => (polynomial_analytic P _).comp (analytic i z hz)
      have near : (fun z => MvPolynomial.eval (s i z) P) =ᶠ[𝓝 t.val] (fun _ => (0:ℂ)) :=
        ev.mono fun z hz => (hP _).symm.trans (vanish _ hz.1)
      exact (hP _).trans (an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const co t.2 near hy)
    · have an : AnalyticOnNhd ℂ (fun z => F (s i z)) B :=
        fun z hz => (F.toContinuousLinearMap.analyticAt _).comp (analytic i z hz)
      exact an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id co t.2 (ev.mono fun _ h => h.2) hy
  refine ⟨i,fun y hy => ⟨analytic i y hy,(actual _ hy).1,(integralRows_apply A _).symm.trans (actual y hy).2,?_⟩⟩
  have fy := (actual y hy).2
  have atB : ∀ᶠ x in 𝓝 (s i y), F x ∈ B :=
    F.toContinuousLinearMap.continuous.continuousAt.eventually (op.mem_nhds (fy.symm ▸ hy))
  have separation (j : J) : ∀ᶠ x in 𝓝 (s i y), s j (F x) = x → i=j := by
    by_cases same : i=j
    · exact .of_forall fun _ _ => same
    have ne : s j (F (s i y)) ≠ s i y := by rw [fy]; exact (distinct y hy).ne (Ne.symm same)
    have ct := ((analytic j _ (fy.symm ▸ hy)).continuousAt.comp
      F.toContinuousLinearMap.continuous.continuousAt).sub continuousAt_id
    have sep := ct.eventually_ne (sub_ne_zero.mpr ne)
    exact sep.mono fun _ h eq => (h (sub_eq_zero.mpr eq)).elim
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [atB,eventually_all.mpr separation] with x hB sep xin
  obtain ⟨j,hj⟩ := cover x xin ((integralRows_apply A x) ▸ hB)
  have eq : i=j := sep j ((integralRows_apply A x).symm ▸ hj)
  exact eq ▸ hj

end EAC.ResultI.StrictCone
end
