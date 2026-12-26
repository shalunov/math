import Sheet1639
import PatchStages1639

/-! Equality modulo the local centre is read by testing all commutators. -/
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

def pullEq (D : EqValue B G) (f : H →* G) : EqValue B H where
  eq a b := D.eq (f a) (f b)
  refl _ := D.refl _
  symm _ _ := D.symm _ _
  trans _ _ _ := D.trans _ _ _
  inv _ _ := by rw [map_inv,map_inv];exact D.inv _ _
  mul _ _ _ _ := by rw [map_mul,map_mul];exact D.mul _ _ _ _

def leftComm (hg : ClassTwo G) (z : G) : G →* G :=
  MonoidHom.mk' (fun x => ⁅x,z⁆) (fun x y => hg.mul_commutator_left x y z)

def rightComm (hg : ClassTwo G) (z : G) : G →* G :=
  MonoidHom.mk' (fun x => ⁅z,x⁆) (fun x y => hg.mul_commutator_right z x y)

def modCenter (D : EqValue B G) (hg : ClassTwo G) : EqValue B G where
  eq a b := ⨅ z : G, D.eq ⁅a,z⁆ ⁅b,z⁆
  refl _ := top_unique (le_iInf fun _ => same D _)
  symm _ _ := iInf_congr fun _ => D.symm _ _
  trans _ _ _ := le_iInf fun z =>
    joinEq (inf_le_left.trans (iInf_le _ z)) (inf_le_right.trans (iInf_le _ z))
  inv a b := by
    refine le_iInf fun z => ?_
    exact (iInf_le _ z).trans ((pullEq D (leftComm hg z)).inv a b)
  mul a b c d := by
    refine le_iInf fun z => ?_
    exact (inf_le_inf (iInf_le _ z) (iInf_le _ z)).trans
      ((pullEq D (leftComm hg z)).mul a b c d)

structure Projection (T : Canvas κ B C) (D : EqValue B G) (hg : ClassTwo G) where
  π : G →* C
  J : Subgroup.center G →* C
  test : ∀ x y, T.D.eq (π x) (π y) = ⨅ z, D.eq ⁅x,z⁆ ⁅y,z⁆
  faithful : ∀ x y, T.D.eq (J x) (J y) = D.eq x.val y.val

theorem project_exists (T : Canvas κ B C) (D : EqValue B G) (hg : ClassTwo G)
    (hs : #G ≤ κ) : Nonempty (Projection T D hg) := by
  obtain ⟨π,hπ⟩ := T.receive G hs (modCenter D hg) (by
    intro x y
    refine le_iInf fun z => ?_
    rw [hg.mul_commutator_left,hg.mul_commutator_left,(hg ⁅x,z⁆ y z).eq]
    exact same _ _)
  obtain ⟨J,hJ⟩ := T.receive (Subgroup.center G) ((mk_subtype_le _).trans hs)
    (pullEq D (Subgroup.center G).subtype) (fun x y => by
      rw [show x*y=y*x from Subtype.ext (Subgroup.mem_center_iff.mp y.property x.val)]
      exact same _ _)
  exact ⟨π,J,fun _ _ => (hπ _ _).symm,fun _ _ => (hJ _ _).symm⟩

end IU1639.NamedGroup.Middle
