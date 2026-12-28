import IU4102ComeagerCut
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a I z o N X p T e : V}

def RealPullRequirement (p T i U : V) : Prop :=
  ∀ x, x ∈ U ↔ ∃ D, val p x D ∧ row T i D

def realPullRequirementF (p T i U : Nat) : F :=
  .all (iffF (.mem 0 (U+1)) (ex (both (valF (p+2) 1 0)
    (rowF (T+2) (i+2) 0))))

theorem realPullRequirementS (s : Nat → V) (p T i U : Nat) :
    sat (realPullRequirementF p T i U) s ↔
      RealPullRequirement (s p) (s T) (s i) (s U) := by
  simp only [realPullRequirementF,RealPullRequirement,sat,iffS,exS,andS,valS,rowS,push]

/-- Exact pullback of dense open diagram tests over the real stream
parameter of the actual physical chart, with no chart isomorphism
or injectivity assumptions. -/
theorem PhysicalChart.pullDiagramTests (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (gT : DiagramTests w I z o N X T) :
    ∃ C, RealTests w C ∧ ∀ x D, val p x D → (Passes w C x ↔ Passes w T D) := by
  obtain ⟨Z,eZ⟩ := graphSpace H w w
  obtain ⟨C,gC,eC⟩ := codedGraph (A := el w)
    (T := fun U => (∀ x, x ∈ U → maps x w w) ∧ RealOpen w U ∧ RealDense w U) H
    ⟨w,fun _ => Iff.rfl⟩ (RealPullRequirement p T) (realPullRequirementF 2 3 1 0)
    (push p fun _ => T) (by intros; simp only [realPullRequirementS,push]) (by
      intro i iw
      obtain ⟨U,iU⟩ := total gT iw
      obtain ⟨B,eB⟩ := sep H Z (fun x => ∃ D, val p x D ∧ row T i D)
        (ex (both (valF 2 1 0) (rowF 3 4 0))) (push p (push T fun _ => i))
        (by intro; simp only [exS,andS,valS,rowS,push])
      have hB : RealPullRequirement p T i B := fun x =>
        (eB x).trans ⟨And.right,fun h => ⟨(eZ x).mpr (typed chart.fn h.choose_spec.1).1,h⟩⟩
      refine ⟨B,⟨?_,?_,?_⟩,fun B' => ⟨fun h => ext H fun x => (h x).trans (hB x).symm,
        fun h => h.symm ▸ hB⟩⟩
      · intro x hx
        obtain ⟨D,xd,_⟩ := (hB x).mp hx
        exact (typed chart.fn xd).1
      · intro x hx
        obtain ⟨D,xd,U',iU',du'⟩ := (hB x).mp hx
        have du : D ∈ U := (unique gT iU' iU) ▸ du'
        obtain ⟨k,kw,open'⟩ := (typed gT iU).2.2.1 D du
        refine ⟨k,kw,fun y gy xy => ?_⟩
        obtain ⟨E,ye⟩ := total chart.fn gy
        have ex := (typed chart.fn ye).2
        exact (hB y).mpr ⟨E,ye,⟨U,iU,open' E ex
          ((chart.openCylinder H hw num bank xd ex k).mpr ⟨y,ye,xy⟩)⟩⟩
      · intro x k gx kw
        obtain ⟨D,xd⟩ := total chart.fn gx
        obtain ⟨E,ex,near,eu⟩ := (typed gT iU).2.2.2 D k (typed chart.fn xd).2 kw
        obtain ⟨y,ye,xy⟩ := (chart.openCylinder H hw num bank xd ex k).mp near
        exact ⟨y,(typed chart.fn ye).1,xy,(hB y).mpr ⟨E,ye,U,iU,eu⟩⟩)
  refine ⟨C,gC,fun x D xd => ⟨?_,?_⟩⟩
  · intro pass i iw
    obtain ⟨U,iU,xU⟩ := pass i iw
    obtain ⟨D',xd',h⟩ := (((eC i U).mp iU).2 x).mp xU
    exact (unique chart.fn xd' xd) ▸ h
  · intro pass i iw
    obtain ⟨U,iU⟩ := total gC iw
    exact ⟨U,iU,(((eC i U).mp iU).2 x).mpr ⟨D,xd,pass i iw⟩⟩

#print axioms PhysicalChart.pullDiagramTests
end IU4102.Native
