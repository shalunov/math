import WordImages1639

/-! The kernel is local and central, and the central map is faithful. Multiplicativity is only required modulo Boolean equality. -/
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
variable {R : EqValue B H} {e : K.Point → H}

theorem reflect (U : Projection T K.congruence hg)
    (hm : ∀ x y, ⊤ ≤ R.eq (e (x*y)) (e x * e y))
    (he : ∀ x y, K.congruence.eq x y ≤ R.eq (e x) (e y))
    (hc : ∀ a b : Subgroup.center K.Point, R.eq (e a.val) (e b.val) =
      K.congruence.eq a.val b.val) :
    Realizes K.congruence R K.p e := by
  refine ⟨fun x y => le_top.trans (hm x y),fun x y q _ =>
    ⟨fun h => h.trans (he _ _),fun h => ?_⟩⟩
  let f : K.Point →* (con q R).Quotient := MonoidHom.mk'
    (fun x => (con q R).mk' (e x)) (fun x y => by
      rw [← map_mul]
      exact (project_eq q R _ _).mpr (le_top.trans (hm _ _)))
  have samef (a b) : f a = f b ↔ q ≤ R.eq (e a) (e b) := project_eq q R _ _
  have central (a b : Subgroup.center K.Point) (g : f a.val = f b.val) :
      q ≤ K.congruence.eq a.val b.val := (samef _ _).mp g |>.trans_eq (hc a b)
  let t := x*y⁻¹
  have ft : f t = f 1 := by
    rw [show t = x*y⁻¹ from rfl,map_mul,map_inv,(samef x y).mpr h,mul_inv_cancel,map_one]
  have hz : U.value q t 0 := by
    change q ≤ T.D.eq (U.π t) (T.ct 1)
    rw [map_one,← U.π.map_one,U.test]
    refine le_iInf fun z => central ⟨⁅t,z⁆,?_⟩ ⟨⁅1,z⁆,?_⟩ ?_
    · exact Subgroup.mem_center_iff.mpr fun a => (hg a t z).eq
    · exact Subgroup.mem_center_iff.mpr fun a => (hg a 1 z).eq
    change f ⁅t,z⁆ = f ⁅1,z⁆
    rw [map_commutatorElement,map_commutatorElement,ft]
  obtain ⟨a,ha⟩ := Projection.local_center hz
  have g : f a.val = f 1 := ((samef _ _).mpr (ha.trans (he _ _))).symm.trans ft
  have eq := joinEq ha (central a 1 g)
  change q ≤ K.congruence.eq (x*y⁻¹) 1 at eq
  simpa only [inv_mul_cancel_right,one_mul] using mulEq eq (same K.congruence y)

end IU1639.NamedGroup.Middle
