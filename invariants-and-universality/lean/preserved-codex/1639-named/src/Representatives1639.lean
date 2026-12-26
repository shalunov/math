import GraphTruth1639
import SectionLower1639

/-! A varying group congruence on a small group gives an actual named
domain and multiplication graph. Each local class has its least label. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
namespace IU1639.NamedGroup
universe u v
variable {κ : Cardinal.{u}} {B S : Type u} [CompleteBooleanAlgebra B] [Group S]
    {p q r : B}

theorem split_join {I : Sort v} {f : I → B} (h : p ≤ ⨆ i, f i)
    (k : ∀ i s, s ≤ p → s ≤ f i → s ≤ q) : p ≤ q := by
  rw [← inf_eq_left.mpr h,inf_iSup_eq]
  exact iSup_le fun i => k i _ inf_le_left inf_le_right

theorem over {p a b : B} (h : ∀ q, q ≤ p → q ≤ a → q ≤ b) : p ≤ a ⇨ b :=
  le_himp_iff.mpr (h _ inf_le_left inf_le_right)

theorem down {p a b : B} (h : p ≤ a ⇨ b) (ha : p ≤ a) : p ≤ b :=
  (le_inf le_rfl ha).trans (le_himp_iff.mp h)

theorem same_bit {X : Type u} {x y : X} (h : p ≤ bit B (x = y)) (hp : ⊥ < p) : x = y := by
  by_contra hn
  exact hp.not_ge (h.trans_eq (bit_neg hn))

theorem split_bit {X : Type u} {x y : X} (h : p ≤ bit B (x = y)) (k : x = y → p ≤ q) :
    p ≤ q := by
  by_cases he : x = y
  · exact k he
  · exact (h.trans_eq (bit_neg he)).trans bot_le

structure Roster (κ : Cardinal.{u}) (B S : Type u) [CompleteBooleanAlgebra B] [Group S] where
  D : EqValue B S
  l : Slot κ → S
  onto : Function.Surjective l

namespace Roster
variable (U : Roster κ B S)

def make (D : EqValue B S) (h : #S ≤ κ) : Roster κ B S where
  D := D
  l := Function.invFun (toOrdinalSlots h)
  onto := (Function.leftInverse_invFun (toOrdinalSlots h).injective).surjective

def live (i : Slot κ) : B := (⨆ j : {j // WellOrderingRel j i}, U.D.eq (U.l i) (U.l j))ᶜ

def atLabel (x : S) (i : Slot κ) : B := U.live i ⊓ U.D.eq x (U.l i)

def A : Table κ B :=
  (U.live,fun z => U.live z.1 ⊓ U.live z.2.1 ⊓ U.atLabel (U.l z.1 * U.l z.2.1) z.2.2)

theorem cover (x : S) : (⨆ i, U.atLabel x i) = ⊤ := by
  have h (i : Slot κ) : U.D.eq x (U.l i) ≤ ⨆ j, U.atLabel x j := by
    refine WellOrderingRel.isWellOrder.wf.induction (C := fun i =>
      U.D.eq x (U.l i) ≤ ⨆ j, U.atLabel x j) i ?_
    intro k ih
    let v := ⨆ j : {j // WellOrderingRel j k}, U.D.eq (U.l k) (U.l j)
    rw [← sup_inf_inf_compl (x := U.D.eq x (U.l k)) (y := v)]
    refine sup_le ?_ (le_iSup_of_le k (inf_comm _ _).le)
    unfold v
    rw [inf_iSup_eq]
    exact iSup_le fun j => (U.D.trans _ _ _).trans (ih _ j.property)
  obtain ⟨i,hi⟩ := U.onto x
  exact top_unique ((U.D.refl x).ge.trans (by simpa only [hi] using h i))

theorem separate {i j : Slot κ} (hi : p ≤ U.live i) (hj : p ≤ U.live j)
    (h : p ≤ U.D.eq (U.l i) (U.l j)) : p ≤ bit B (i = j) := by
  have off {a b : Slot κ} (ha : p ≤ U.live a) (hab : WellOrderingRel b a)
      (he : p ≤ U.D.eq (U.l a) (U.l b)) : p ≤ ⊥ :=
    (le_inf (he.trans (le_iSup (fun z : {z // WellOrderingRel z a} =>
      U.D.eq (U.l a) (U.l z)) ⟨b,hab⟩)) ha).trans_eq inf_compl_eq_bot
  rcases trichotomous_of WellOrderingRel i j with hl|he|hr
  · exact (off hj hl (h.trans_eq (U.D.symm _ _))).trans bot_le
  · exact le_top.trans (bit_pos he).ge
  · exact (off hi hr h).trans bot_le

theorem step {x y z : S} (h : p ≤ U.D.eq x y) (k : p ≤ U.D.eq y z) :
    p ≤ U.D.eq x z := (le_inf h k).trans (U.D.trans _ _ _)

theorem mul {x y z w : S} (h : p ≤ U.D.eq x y) (k : p ≤ U.D.eq z w) :
    p ≤ U.D.eq (x*z) (y*w) := (le_inf h k).trans (U.D.mul _ _ _ _)

theorem refl (x : S) : p ≤ U.D.eq x x := le_top.trans (U.D.refl _).ge

theorem back {x y : S} (h : p ≤ U.D.eq x y) : p ≤ U.D.eq y x := h.trans_eq (U.D.symm _ _)

theorem point {x : S} {i j : Slot κ} (hi : p ≤ U.atLabel x i)
    (hj : p ≤ U.atLabel x j) : p ≤ bit B (i = j) :=
  U.separate (hi.trans inf_le_left) (hj.trans inf_le_left)
    (U.step (U.back (hi.trans inf_le_right)) (hj.trans inf_le_right))

theorem choose_label (x : S)
    (k : ∀ i s, s ≤ p → s ≤ U.atLabel x i → s ≤ q) : p ≤ q :=
  split_join (le_top.trans (U.cover x).ge) k

theorem product {x y : S} {i j k : Slot κ} (hi : p ≤ U.atLabel x i)
    (hj : p ≤ U.atLabel y j) (hk : p ≤ U.atLabel (x*y) k) :
    p ≤ U.A.2 (i,j,k) :=
  le_inf (le_inf (hi.trans inf_le_left) (hj.trans inf_le_left))
    (le_inf (hk.trans inf_le_left)
      (U.step (U.back (U.mul (hi.trans inf_le_right) (hj.trans inf_le_right))) (hk.trans inf_le_right)))

theorem canonical {i : Slot κ} (h : p ≤ U.live i) : p ≤ U.atLabel (U.l i) i :=
  le_inf h (U.refl _)

theorem typed : U.A.1 = U.live := rfl

theorem group : groupTest U.A = ⊤ := by
  apply top_unique
  unfold groupTest
  refine le_inf (le_inf (le_inf (le_inf ?_ ?_) ?_) ?_) ?_
  · exact le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => over fun _ _ h =>
      le_inf (h.trans inf_le_left) (h.trans (inf_le_right.trans inf_le_left))
  · refine le_iInf fun i => le_iInf fun j => over fun _ _ h => ?_
    exact U.choose_label (U.l i * U.l j) fun k _ ht hk => le_iSup_of_le k (le_inf (ht.trans h) hk)
  · exact le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ =>
      over fun _ _ h => U.point (h.trans (inf_le_left.trans inf_le_right))
        (h.trans (inf_le_right.trans inf_le_right))
  · refine U.choose_label 1 fun e _ _ he => le_iSup_of_le e
      (le_inf (he.trans inf_le_left) (le_iInf fun i => over fun s hs hi => ?_))
    have hy := U.canonical hi
    have hu := hs.trans he
    refine le_inf (le_inf (U.product hu hy (by rw [one_mul]; exact hy))
      (U.product hy hu (by rw [mul_one]; exact hy))) ?_
    exact U.choose_label (U.l i)⁻¹ fun j _ ht hj => le_iSup_of_le j
      (U.product hj (ht.trans hy) (by rw [inv_mul_cancel]; exact ht.trans hu))
  · refine le_iInf fun x => le_iInf fun y => le_iInf fun z => le_iInf fun a => le_iInf fun b =>
      le_iInf fun c => over fun s _ h => ?_
    have ha : s ≤ U.A.2 (x,y,a) := h.trans (inf_le_left.trans inf_le_left)
    have hb : s ≤ U.A.2 (y,z,b) := h.trans (inf_le_left.trans inf_le_right)
    have hc : s ≤ U.A.2 (a,z,c) := h.trans inf_le_right
    refine le_inf (le_inf (ha.trans (inf_le_left.trans inf_le_left))
      (hb.trans (inf_le_right.trans inf_le_left))) (le_inf (hc.trans (inf_le_right.trans inf_le_left)) ?_)
    have t : s ≤ U.D.eq (U.l x * U.l y) (U.l a) := ha.trans (inf_le_right.trans inf_le_right)
    have v : s ≤ U.D.eq (U.l y * U.l z) (U.l b) := hb.trans (inf_le_right.trans inf_le_right)
    refine U.step (U.mul (U.refl (U.l x)) (U.back v)) ?_
    rw [← mul_assoc]
    exact U.step (U.mul t (U.refl _)) (hc.trans (inf_le_right.trans inf_le_right))

end Roster
end IU1639.NamedGroup
