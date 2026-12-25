import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Fintype.Basic

/-! Printed §15.12.7 (uni:mb:one-horn), exact finite positive arm.
This is the actual Mathlib eight-element dihedral group, and the exact
eleven masks and both rows of the printed antecedent. -/

namespace InvariantsUniversality.OneHornD8

inductive Mask
  | P | Q | Z | Zprime | W | U | u | v | t | D | Dprime
  deriving DecidableEq

def commutator {G : Type*} [Group G] (x y : G) : G :=
  x * y * x⁻¹ * y⁻¹

structure OriginalMaskFrame (G : Type*) where
  a : G
  b : G
  x : Mask→G
  y : Mask→G

namespace OriginalMaskFrame

variable {G : Type*} [Group G] (F : OriginalMaskFrame G)

def e (X : Mask) : G := commutator (F.x X) F.b

def m (X Y : Mask) : G := commutator (F.x X) (F.y Y)

def Guards : Prop :=
  ∀ X,commutator (F.x X) F.a=1 ∧ commutator (F.y X) F.b=1 ∧
    F.e X=commutator F.a (F.y X)

def Antecedent : Prop :=
  F.Guards ∧
    F.m .P .u=F.e .Z ∧ F.m .Q .v=F.e .Zprime ∧
    F.m .u .W=F.m .v .W ∧ F.m .v .W=F.m .U .t ∧
    F.m .P .U=F.m .Q .U ∧ F.m .Z .W=F.e .D ∧ F.m .Zprime .W=F.e .Dprime

def Conclusion : Prop := F.e .D=F.e .Dprime

end OriginalMaskFrame

abbrev ActualD8 := DihedralGroup 4

def d8CentralBit (b : Bool) : ActualD8 :=
  if b then DihedralGroup.r 2 else 1

def d8AbelianBits : ActualD8 → Bool×Bool
  | .r k => let b := k.val % 2 == 1; (b,b)
  | .sr k => let b := k.val % 2 == 1; (!b,b)

def determinantBit (a b : Bool×Bool) : Bool :=
  Bool.xor (a.1 && b.2) (a.2 && b.1)

def scaleBit (s : Bool) (a : Bool×Bool) : Bool×Bool :=
  (s && a.1,s && a.2)

theorem d8CentralBit_injective : Function.Injective d8CentralBit := by
  change ∀ a b : Bool,d8CentralBit a=d8CentralBit b → a=b
  decide

/-- This is the actual 8×8 commutator table, not a stipulated bilinear
pairing. kernel reduction checks only its finite concrete entries. -/
theorem d8_commutator_table :
    ∀ x y : ActualD8,
      commutator x y = d8CentralBit (determinantBit (d8AbelianBits x) (d8AbelianBits y)) := by
  decide

private theorem determinant_dependent_read_zero :
    ∀ a b x y : Bool×Bool,
      determinantBit a b=false → determinantBit x a=false → determinantBit y b=false →
      determinantBit x b=determinantBit a y → determinantBit x b=false := by
  decide

private theorem determinant_independent_guard_read :
    ∀ a b x y : Bool×Bool,
      determinantBit a b=true → determinantBit x a=false → determinantBit y b=false →
      determinantBit x b=determinantBit a y →
      x=scaleBit (determinantBit x b) a ∧ y=scaleBit (determinantBit x b) b := by
  decide

private theorem determinant_scale :
    ∀ s t : Bool,∀ a b : Bool×Bool,
      determinantBit (scaleBit s a) (scaleBit t b) = ((s && t) && determinantBit a b) := by
  decide

theorem actualD8_satisfies_original_eleven_mask_Horn (F : OriginalMaskFrame ActualD8) :
    F.Antecedent → F.Conclusion := by
  rintro ⟨hGuard,hP,hQ,huv,hvt,hPQ,hD,hDprime⟩
  let a := d8AbelianBits F.a
  let b := d8AbelianBits F.b
  let s (X : Mask) := determinantBit (d8AbelianBits (F.x X)) b
  have eRead (X : Mask) : F.e X=d8CentralBit (s X) :=
    d8_commutator_table _ _
  have reads (X : Mask) :
      determinantBit (d8AbelianBits (F.x X)) a=false ∧
      determinantBit (d8AbelianBits (F.y X)) b=false ∧
      determinantBit (d8AbelianBits (F.x X)) b=determinantBit a (d8AbelianBits (F.y X)) := by
    have g := hGuard X
    simp only [OriginalMaskFrame.e,d8_commutator_table] at g
    exact ⟨d8CentralBit_injective g.1,d8CentralBit_injective g.2.1,d8CentralBit_injective g.2.2⟩
  change F.e .D=F.e .Dprime
  cases h : determinantBit a b with
  | false =>
    have off (X : Mask) : s X=false :=
      determinant_dependent_read_zero _ _ _ _ h (reads X).1 (reads X).2.1 (reads X).2.2
    rw [eRead,eRead,off .D,off .Dprime]
  | true =>
    have hscale (X : Mask) :
        d8AbelianBits (F.x X)=scaleBit (s X) a ∧ d8AbelianBits (F.y X)=scaleBit (s X) b :=
      determinant_independent_guard_read _ _ _ _ h (reads X).1 (reads X).2.1 (reads X).2.2
    have mRead (X Y : Mask) : F.m X Y=d8CentralBit (s X && s Y) := by
      unfold OriginalMaskFrame.m
      rw [d8_commutator_table,(hscale X).1,(hscale Y).2,determinant_scale,h] <;> simp
    have z : (s .P && s .u) = s .Z :=
      d8CentralBit_injective ((mRead _ _).symm.trans (hP.trans (eRead _)))
    have z' : (s .Q && s .v) = s .Zprime :=
      d8CentralBit_injective ((mRead _ _).symm.trans (hQ.trans (eRead _)))
    have uv : (s .u && s .W) = (s .v && s .W) :=
      d8CentralBit_injective ((mRead _ _).symm.trans (huv.trans (mRead _ _)))
    have vt : (s .v && s .W) = (s .U && s .t) :=
      d8CentralBit_injective ((mRead _ _).symm.trans (hvt.trans (mRead _ _)))
    have pq : (s .P && s .U) = (s .Q && s .U) :=
      d8CentralBit_injective ((mRead _ _).symm.trans (hPQ.trans (mRead _ _)))
    have d : (s .Z && s .W) = s .D :=
      d8CentralBit_injective ((mRead _ _).symm.trans (hD.trans (eRead _)))
    have d' : (s .Zprime && s .W) = s .Dprime :=
      d8CentralBit_injective ((mRead _ _).symm.trans (hDprime.trans (eRead _)))
    rw [eRead,eRead]
    apply congrArg d8CentralBit
    calc
      s .D = (s .Z && s .W) := d.symm
      _ = ((s .P && s .u) && s .W) := by rw [z]
      _ = (s .P && (s .u && s .W)) := Bool.and_assoc _ _ _
      _ = (s .P && (s .U && s .t)) := by rw [uv,vt]
      _ = ((s .P && s .U) && s .t) := (Bool.and_assoc _ _ _).symm
      _ = ((s .Q && s .U) && s .t) := by rw [pq]
      _ = (s .Q && (s .U && s .t)) := Bool.and_assoc _ _ _
      _ = (s .Q && (s .v && s .W)) := by rw [vt]
      _ = ((s .Q && s .v) && s .W) := (Bool.and_assoc _ _ _).symm
      _ = (s .Zprime && s .W) := by rw [z']
      _ = s .Dprime := d'

end InvariantsUniversality.OneHornD8

#print axioms InvariantsUniversality.OneHornD8.actualD8_satisfies_original_eleven_mask_Horn
