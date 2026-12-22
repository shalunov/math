module
public import StrictBranchSelection14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {X : Set (Vec n)} {A : Rows 2 n}

/-- For every dominant integral two-row projection of any irreducible
complex algebraic surface, there exists an *actual* local holomorphic
inverse over a neighbourhood which meets the imaginary base. The sheet
itself, its inverse on X, and its analytic regularity are proved, without
a primitive-element, smooth-chart, or fibre-surjectivity assumption. -/
theorem imaginary_branch (hx : ClosedPrime X) (dim : ¬ AtLeast X id 3)
    (dom : Dominant X (addMap A)) :
    ∃ v : Fin 2 → ℝ, ∃ O : Set (Vec 2), IsOpen O ∧ imaginaryBase v ∈ O ∧
      ∃ s : Vec 2 → Vec n, BranchOver X A O s := by
  classical
  choose p hp pn he using coordinate_vertical_prime hx dim A dom
  obtain ⟨v,hv⟩ := simultaneous_simple_fibre p hp pn
  let u := imaginaryBase v
  choose J g base localg using fun j => local_root_bank (p j) u (pn j) (hv j).1 (hv j).2
  let Label := ∀ j, ↥(J j)
  let s (i : Label) (y : Vec 2) : Vec n := fun j => g j (i j) y
  have local' : ∀ᶠ y in 𝓝 u, (∀ i : Label, AnalyticAt ℂ (s i) y) ∧
      Function.Injective (fun i => s i y) ∧
      ∀ x ∈ X, addMap A x = y → ∃ i : Label, s i y = x := by
    filter_upwards [eventually_all.mpr localg] with y loc
    refine ⟨fun i => AnalyticAt.pi fun j => (loc j).1 (i j),?_,?_⟩
    · intro i k eq
      exact funext fun j => (loc j).2.1 (congrFun eq j)
    · intro x xh eq
      have pick (j : Fin n) : ∃ i : ↥(J j), g j i y = x j :=
        ((loc j).2.2 (x j)).mp (eq ▸ he j x xh)
      choose i hi using pick
      exact ⟨i,funext hi⟩
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp local'
  let B := Metric.ball u r
  have ub : u ∈ B := Metric.mem_ball_self hr
  obtain ⟨i,branch⟩ := select_genuine_branch hx dom (B := B) Metric.isOpen_ball
    (convex_ball u r).isPreconnected ⟨u,ub⟩ s
    (fun i y hy => (sub hy).1 i) (fun y hy => (sub hy).2.1)
    (fun x xh hb => (sub hb).2.2 x xh rfl)
  exact ⟨v,B,Metric.isOpen_ball,ub,s i,branch⟩

/-- At an actual good tropical direction, no holomorphic-sheet existence
obligation remains in *any* rank. Locating an open imaginary region of
real traces in the closure of a regular tropical flat is still required. -/
theorem good_direction_has_branch {W : Set (Point n)} (hx : ClosedPrime X) (dim : ¬AtLeast X id 3)
    (gd : GoodDirection W X) :
    ∃ A : Rows 2 n, Indep A ∧ Dominant X (addMap A) ∧ (RegularFlat W A).Nonempty ∧
      ∃ v : Fin 2 → ℝ, ∃ O : Set (Vec 2), IsOpen O ∧ imaginaryBase v ∈ O ∧
        ∃ s : Vec 2 → Vec n, BranchOver X A O s := by
  obtain ⟨A,hi,dom,reg⟩ := gd
  exact ⟨A,hi,dom,reg,imaginary_branch hx dim dom⟩

end EAC.ResultI.StrictCone
end
