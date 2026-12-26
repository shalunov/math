import Lifts1639
import HandleForms1639

/-! The triangular commutator table and its actual legal support. Both degree constraints follow from central powers of the cut lifts. -/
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
variable {l : ℕ} {A : Type u} [AddCommGroup A] {t : A →+ A →+ Additive C}
  {h : ∀ x : A, m • x = 0}
namespace Projection.Basis

variable (W : U.Basis n l)

abbrev deg (i : W.S) := addOrderOf i.val.2
def mark (i j : W.S) := commutatorCentralMark hg (W.g i) (W.g j)
def dye (i j : W.S) := Additive.ofMul (U.J (W.mark i j))

theorem self (i : W.S) : W.dye i i = 0 := by
  have he : W.mark i i = 1 := Subtype.ext (commutatorElement_self _)
  rw [dye,he,map_one,ofMul_one]

theorem skew (i j : W.S) : -W.dye j i = W.dye i j := by
  have he : (W.mark j i)⁻¹ = W.mark i j := Subtype.ext (commutatorElement_inv _ _)
  rw [dye,dye,← ofMul_inv,← map_inv,he]

theorem vanish (i j : W.S) : W.deg i • W.dye i j = 0 := by
  have e : W.mark i j ^ W.deg i = 1 := by
    apply Subtype.ext
    change ⁅W.g i,W.g j⁆ ^ W.deg i = 1
    rw [← show ⁅W.g i ^ W.deg i,W.g j⁆ = ⁅W.g i,W.g j⁆ ^ W.deg i from
      map_pow (leftComm hg _) _ _]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (W.central i) _).symm
  rw [dye,← ofMul_pow,← map_pow,e,map_one,ofMul_one]

theorem small (hk : ℵ₀ ≤ κ) (hb : #B ≤ κ) : #W.S ≤ κ := by
  apply (mk_subtype_le _).trans
  rw [mk_prod,lift_id,lift_id,smallDivisible_card hk]
  exact (mul_le_mul' hb le_rfl).trans_eq (Cardinal.mul_eq_self hk)

theorem realize (ht : Handles κ n t) (hs : #W.S ≤ κ) :
    ∃ r c : W.S → A, (∀ i, W.deg i • r i = 0 ∧ W.deg i • c i = 0) ∧
      (∀ i, t (r i) (c i) = 0) ∧
      ∀ i j, t (r i) (c j) - t (r j) (c i) = W.dye i j := by
  classical
  let s := toOrdinalSlots hs
  let M (i j : W.S) := if s i < s j then W.dye i j else 0
  have hm (i j : W.S) : W.deg i • M i j = 0 ∧ W.deg j • M i j = 0 := by
    unfold M
    split
    · refine ⟨W.vanish i j,?_⟩
      rw [← W.skew i j,smul_neg,W.vanish,neg_zero]
    exact ⟨smul_zero _,smul_zero _⟩
  obtain ⟨r,c,hr,he⟩ := ht W.S hs W.deg W.divides M hm
  refine ⟨r,c,hr,fun i => ?_,fun i j => ?_⟩
  · rw [he];simp [M]
  rw [he,he]
  rcases lt_trichotomy (s i) (s j) with h|h|h
  · simp [M,h,h.not_gt]
  · obtain rfl := s.injective h
    rw [sub_self,W.self]
  simp [M,h,h.not_gt,W.skew]

end Projection.Basis

end IU1639.NamedGroup.Middle
