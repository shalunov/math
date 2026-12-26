import ModCenter1639

/-! Boolean equality of pairs in the fixed receiver. Both axes are discrete and the centre has its original section equality. -/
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
variable {A : Type u} [AddCommGroup A] {I : Type u}
open PairingGroup
variable {t : A →+ A →+ Additive C} {T : Canvas κ B C}

def pairEq (D : EqValue B C) (t : A →+ A →+ Additive C)
    (x y : PairingGroup t) := bit B ((x.left,x.right) = (y.left,y.right)) ⊓
      D.eq x.center.toMul y.center.toMul

variable {D : EqValue B C} {x y : PairingGroup t}

theorem pair_elim (h : p ≤ pairEq D t x y)
    (f : x.left = y.left → x.right = y.right → p ≤ D.eq x.center.toMul y.center.toMul →
      p ≤ q) : p ≤ q :=
  split_bit (h.trans inf_le_left) fun e =>
    f (congrArg Prod.fst e) (congrArg Prod.snd e) (h.trans inf_le_right)

theorem pair_intro (a : x.left = y.left) (b : x.right = y.right)
    (c : p ≤ D.eq x.center.toMul y.center.toMul) :
    p ≤ pairEq D t x y := le_inf (le_top.trans (bit_pos (Prod.ext a b)).ge) c

def pairValue (D : EqValue B C) (t : A →+ A →+ Additive C) : EqValue B (PairingGroup t) where
  eq := pairEq D t
  refl _ := top_unique (pair_intro rfl rfl (same _ _))
  symm _ _ := le_antisymm
    (pair_elim le_rfl fun a b c => pair_intro a.symm b.symm (flipEq c))
    (pair_elim le_rfl fun a b c => pair_intro a.symm b.symm (flipEq c))
  trans _ _ _ := pair_elim inf_le_left fun a b c => pair_elim inf_le_right fun d e f =>
    pair_intro (a.trans d) (b.trans e) (joinEq c f)
  mul x y z w := by
    refine pair_elim inf_le_left fun a b c => pair_elim inf_le_right fun d e f =>
      pair_intro (congrArg₂ (· + ·) a d) (congrArg₂ (· + ·) b e) ?_
    rw [mul_center,mul_center,a,e]
    exact mulEq (mulEq c f) (same D (t y.left w.right).toMul)
  inv x y := by
    refine pair_elim le_rfl fun a b c => pair_intro (congrArg Neg.neg a) (congrArg Neg.neg b) ?_
    rw [inv_center,inv_center,a,b]
    exact mulEq (invEq c) (same D (t y.left y.right).toMul)

def axis (t : A →+ A →+ Additive C) : C →* PairingGroup t :=
  (centerEmbedding t).comp (MonoidHom.mk' (fun x => Multiplicative.ofAdd
    (Additive.ofMul x)) (fun _ _ => rfl))

theorem axis_eq (x y : C) : (pairValue D t).eq (axis t x) (axis t y) = D.eq x y :=
  le_antisymm inf_le_right (pair_intro rfl rfl le_rfl)

theorem axis_comm (x : C) : axis t x ∈ Subgroup.center (PairingGroup t) :=
  Subgroup.mem_center_iff.mpr fun z => (center_commutes z
    (Multiplicative.ofAdd (Additive.ofMul x))).eq

end IU1639.NamedGroup.Middle
