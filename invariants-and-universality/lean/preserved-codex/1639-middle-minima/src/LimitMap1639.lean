import Selections1639
import Reflect1639
import Tails1639

/-! The diagonal map over all factorial levels preserves and reflects equality on every subcondition, with no global bound on denominators. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}
variable {C : Type u} [CommGroup C] {G H : Type u} [Group G] [Group H]
    {m n : ℕ}
variable {T : Canvas κ B C} {K : Fiber κ B} {hg : ClassTwo K.Point}
  {U : Projection T K.congruence hg} {a : SmallDivisible κ} {x y : K.Point}
variable {R : Roster κ B H} {j : Subgroup.center K.Point →* H}

theorem limit_map (U : Projection T K.congruence hg) (ha : Agrees R.D j)
    (h : ∀ l : ℕ, ∃ (W : U.Basis n l) (f : W.S → H), Matches W j f) :
    ∃ e, Realizes K.congruence (tails (fib R ⊤).congruence) K.p e := by
  choose W f hM using h
  choose e he using fun l => select_images (hM l) ha
  let y (x : K.Point) := fun l => e l x
  refine ⟨y,reflect U ?_ ?_ ?_⟩
  · intro x z
    refine by_pieces fun p hp _ => ?_
    obtain ⟨q,hq,hqp,a,hx,N,hN⟩ := U.enters x hp
    obtain ⟨r,hr,hrq,b,hz,M,hM'⟩ := U.enters z hq
    refine ⟨_,hr,hrq.trans hqp,tail_intro (N := max N M) fun l hl => ?_⟩
    exact (he l).product (hx.mono hrq)
      (level_anti U.anti _ hrq (hN l ((le_max_left _ _).trans hl)))
      hz (hM' l ((le_max_right _ _).trans hl))
  · intro x z
    refine by_pieces fun p hp heq => ?_
    obtain ⟨q,hq,hqp,a,hx,N,hN⟩ := U.enters x hp
    exact ⟨_,hq,hqp,tail_intro (N := N) fun l hl =>
      (he l).preserves hx (hN l hl) (hqp.trans heq)⟩
  intro a b
  have center (a : Subgroup.center K.Point) :
      y a.val = fun _ => pointHom R ⊤ (j a) := funext fun l => (he l).central a
  rw [center,center,tails_constant,← ha a b]
  exact le_antisymm ((pt_iff R le_top _ _).mp le_rfl) ((pt_iff R le_top _ _).mpr le_rfl)

end IU1639.NamedGroup.Middle
