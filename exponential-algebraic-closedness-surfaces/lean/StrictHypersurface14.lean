module
public import StrictAnalyticImplicit14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {X : Set (Vec n)} {A : Rows 2 n}

theorem branch_from_germ {s : Vec 2 → Vec n} {u : Vec 2} (han : AnalyticAt ℂ s u)
    (hr : ∀ᶠ y in 𝓝 u, s y ∈ X ∧ addMap A (s y) = y)
    (hl : ∀ᶠ x in 𝓝 (s u), x ∈ X → s (addMap A x) = x) :
    ∃ O, IsOpen O ∧ u ∈ O ∧ BranchOver X A O s := by
  have loc : ∀ᶠ y in 𝓝 u, AnalyticAt ℂ s y ∧ s y ∈ X ∧ addMap A (s y) = y ∧
      ∀ᶠ x in 𝓝[X] (s y), s (addMap A x) = x := by
    filter_upwards [han.eventually_analyticAt,hr,han.continuousAt.eventually
      (eventually_eventually_nhds.mpr hl)] with y ha h1 h2
    exact ⟨ha,h1.1,h1.2,eventually_nhdsWithin_iff.mpr h2⟩
  obtain ⟨O,sub,ho,hm⟩ := mem_nhds_iff.mp loc
  exact ⟨O,ho,hm,fun _ hx => sub hx⟩

/-- Local analytic hypersurface presentation with nonzero vertical derivative
in any full coordinate chart extending the selected projection. -/
theorem branch_of_hypersurface {X : Set (Vec 3)} {A : Rows 2 3}
    (e : Vec 3 ≃L[ℂ] (Vec 2 × ℂ)) (pr : ∀ x, (e x).1 = addMap A x)
    {u : Vec 2} {t d : ℂ} {F : (Vec 2 × ℂ) → ℂ}
    (ha : AnalyticAt ℂ F (u,t)) (h0 : F (u,t) = 0)
    (hd : HasDerivAt (fun y => F (u,y)) d t) (hn : d ≠ 0)
    (he : ∀ᶠ w in 𝓝 (u,t), F w = 0 ↔ e.symm w ∈ X) :
    ∃ O, IsOpen O ∧ u ∈ O ∧ ∃ s, BranchOver X A O s := by
  obtain ⟨g,hg,hc,hsol,huni⟩ := analytic_simple_branch ha h0 hd hn
  let s (y : Vec 2) := e.symm (y,g y)
  have eq : (u,g u) = (u,t) := Prod.ext rfl hc
  have hpair : AnalyticAt ℂ (fun y => (y,g y)) u := analyticAt_id.prod hg
  have hct : Tendsto (fun y => (y,g y)) (𝓝 u) (𝓝 (u,t)) := eq ▸ hpair.continuousAt.tendsto
  have hs : AnalyticAt ℂ s u := e.symm.toContinuousLinearMap.analyticAt _ |>.comp hpair
  have hr : ∀ᶠ y in 𝓝 u, s y ∈ X ∧ addMap A (s y) = y := by
    filter_upwards [hct.eventually he,hsol] with y h hh
    exact ⟨h.mp hh,(pr _).symm.trans (congrArg Prod.fst (e.apply_symm_apply _))⟩
  have eh : e (s u) = (u,t) := (e.apply_symm_apply _).trans eq
  have ct' : Tendsto e (𝓝 (s u)) (𝓝 (u,t)) := eh ▸ e.continuous.continuousAt.tendsto
  have hl : ∀ᶠ x in 𝓝 (s u), x ∈ X → s (addMap A x) = x := by
    filter_upwards [ct'.eventually he, ct'.eventually huni] with x hh eq' hx
    have z := eq' (hh.mpr (by simpa using hx))
    apply e.injective
    rw [show e (s (addMap A x)) = _ from e.apply_symm_apply _]
    exact Prod.ext (pr x).symm (by simpa [pr] using z)
  obtain ⟨O,op,hu,br⟩ := branch_from_germ hs hr hl
  exact ⟨O,op,hu,s,br⟩

/-- Only the algebraic regular-fibre construction remains for contact on a
nonplanar three-dimensional ambient cone: one regular imaginary fibre of a
locally defining equation suffices, rather than a pre-built analytic sheet. -/
theorem contact_of_simple_imaginary {V W : Set (Point 3)} {X : Set (Vec 3)} {R : Point 3 → Prop}
    {A : Rows 2 3} (h : FiberModel V R W) (hx : InitialComponent V X)
    (hi : Indep A) (dom : Dominant X (addMap A)) (reg : (RegularFlat W A).Nonempty)
    (e : Vec 3 ≃L[ℂ] (Vec 2 × ℂ)) (pr : ∀ x, (e x).1 = addMap A x)
    (v : Fin 2 → ℝ) {t d : ℂ} {F : (Vec 2 × ℂ) → ℂ}
    (ha : AnalyticAt ℂ F (imaginaryBase v,t)) (h0 : F (imaginaryBase v,t) = 0)
    (hd : HasDerivAt (fun y => F (imaginaryBase v,y)) d t) (hn : d ≠ 0)
    (he : ∀ᶠ w in 𝓝 (imaginaryBase v,t), F w = 0 ↔ e.symm w ∈ X) : OrdinarySheet W X := by
  obtain ⟨O,op,hit,s,br⟩ := branch_of_hypersurface e pr ha h0 hd hn he
  exact contact_of_one_imaginary h hx hi dom reg op br ⟨v,hit⟩

end EAC.ResultI.StrictCone
end
