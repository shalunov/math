module
public import IUPrintedActiveMiddleCoreExactStock
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Field.ULift
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.LinearCombination
public import IUPrintedActiveMiddleUniversalityExactStock

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
universe u
noncomputable section

variable {K A : Type u} [Field K] [AddCommGroup A] [Module K A]
variable {p : A→ₗ[K]A→ₗ[K]A}

def bchSymmetricThird (p : A→ₗ[K]A→ₗ[K]A) (x y : A) : A :=
  p x (p x y)+p y (p y x)

def classThreeBCH (p : A→ₗ[K]A→ₗ[K]A) (a b : K) (x y : A) : A :=
  x+y+a • p x y+b • bchSymmetricThird p x y

namespace ClassThreeBCH

theorem rightTriple_congr_square (h : LieLaw p) (h4 : FourthZero p)
    {x x' y y' z z' : A} (hx : x-x'∈square p) (hy : y-y'∈square p) (hz : z-z'∈square p) :
    p x (p y z)=p x' (p y' z') := by
  have e₁ : p x (p y z)=p x' (p y z) :=
    sub_eq_zero.mp (by
      simpa only [map_sub,LinearMap.sub_apply] using
        square_square_zero (Or.inr h) h4 hx (product_mem_square p y z))
  have e₂ : p x' (p y z)=p x' (p y' z) :=
    sub_eq_zero.mp (by
      simpa only [map_sub,LinearMap.sub_apply] using
        (annihilator_test (square_left_annihilates (Or.inr h) h4 hy z) x').2)
  have e₃ : p x' (p y' z)=p x' (p y' z') :=
    sub_eq_zero.mp (by
      simpa only [map_sub] using
        (annihilator_test (square_right_annihilates (Or.inr h) h4 hz y') x').2)
  exact e₁.trans (e₂.trans e₃)

theorem symmetricThird_congr_square (h : LieLaw p) (h4 : FourthZero p)
    {x x' y y' : A} (hx : x-x'∈square p) (hy : y-y'∈square p) :
    bchSymmetricThird p x y=bchSymmetricThird p x' y' := by
  rw [bchSymmetricThird,bchSymmetricThird,
    rightTriple_congr_square h h4 hx hx hy,rightTriple_congr_square h h4 hy hy hx]

theorem symmetricThird_annihilates (h : LieLaw p) (h4 : FourthZero p) (x y : A) :
    bchSymmetricThird p x y∈annihilator p :=
  Submodule.add_mem _ (rawRightTriple_annihilates (Or.inr h) h4 x x y)
    (rawRightTriple_annihilates (Or.inr h) h4 y y x)

theorem ad_left_BCH (h : LieLaw p) (h4 : FourthZero p) (a b : K) (x y z : A) :
    p (classThreeBCH p a b x y) z=p x z+p y z+a • p (p x y) z := by
  simp only [classThreeBCH,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    (annihilator_test (symmetricThird_annihilates h h4 x y) z).1,smul_zero,add_zero]

theorem ad_right_BCH (h : LieLaw p) (h4 : FourthZero p) (a b : K) (x y z : A) :
    p z (classThreeBCH p a b x y)=p z x+p z y+a • p z (p x y) := by
  simp only [classThreeBCH,map_add,map_smul,
    (annihilator_test (symmetricThird_annihilates h h4 x y) z).2,smul_zero,add_zero]

theorem BCH_minus_linear_in_square (a b : K) (x y : A) :
    classThreeBCH p a b x y-(x+y)∈square p := by
  have he : classThreeBCH p a b x y-(x+y)=a • p x y+b • bchSymmetricThird p x y := by
    unfold classThreeBCH
    abel
  rw [he]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (product_mem_square p x y))
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (product_mem_square p _ _) (product_mem_square p _ _)))

theorem symmetricThird_BCH_left (h : LieLaw p) (h4 : FourthZero p) (a b : K) (x y z : A) :
    bchSymmetricThird p (classThreeBCH p a b x y) z=bchSymmetricThird p (x+y) z :=
  symmetricThird_congr_square h h4 (BCH_minus_linear_in_square a b x y)
    (by rw [sub_self]; exact Submodule.zero_mem _)

theorem symmetricThird_BCH_right (h : LieLaw p) (h4 : FourthZero p) (a b : K) (x y z : A) :
    bchSymmetricThird p x (classThreeBCH p a b y z)=bchSymmetricThird p x (y+z) :=
  symmetricThird_congr_square h h4 (by rw [sub_self]; exact Submodule.zero_mem _)
    (BCH_minus_linear_in_square a b y z)

theorem symmetricThird_difference (h : LieLaw p) (x y z : A) :
    bchSymmetricThird p x y + bchSymmetricThird p (x+y) z =
      bchSymmetricThird p y z + bchSymmetricThird p x (y+z) + (3:K) • p y (p x z) := by
  have hd : p y (p z x)= -(p y (p x z)) := by rw [h.antisymmetric z x,map_neg]
  have hc : p z (p y x)= -(p z (p x y)) := by rw [h.antisymmetric y x,map_neg]
  have hJ : p x (p y z)=p y (p x z)-p z (p x y) := by
    rw [h.2 x y z,h.antisymmetric (p x y) z]
    abel
  simp only [bchSymmetricThird,map_add,LinearMap.add_apply]
  rw [hd,hc,hJ]
  change _ = _ + ((3:ℕ):K) • p y (p x z)
  rw [Nat.cast_smul_eq_nsmul K]
  abel

theorem associator_central_balance (h : LieLaw p) (a b : K) (hs : a*a=3*b) (x y z : A) :
    a • (a • p (p x y) z) + (b • bchSymmetricThird p x y + b • bchSymmetricThird p (x+y) z) =
      a • (a • p x (p y z)) + (b • bchSymmetricThird p y z + b • bchSymmetricThird p x (y+z)) := by
  rw [←smul_add b (bchSymmetricThird p x y),symmetricThird_difference h x y z]
  rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,hs,mul_comm b 3,h.2 x y z,smul_add]
  abel

theorem associative (h : LieLaw p) (h4 : FourthZero p) (a b : K) (hs : a*a=3*b) :
    ∀ x y z,classThreeBCH p a b (classThreeBCH p a b x y) z =
      classThreeBCH p a b x (classThreeBCH p a b y z) := by
  intro x y z
  let S₀ := x+y+z+a • p x y+a • p x z+a • p y z
  have hl : classThreeBCH p a b (classThreeBCH p a b x y) z =
      S₀ + (a • (a • p (p x y) z) + (b • bchSymmetricThird p x y + b • bchSymmetricThird p (x+y) z)) := by
    change classThreeBCH p a b x y+z+a • p (classThreeBCH p a b x y) z+
      b • bchSymmetricThird p (classThreeBCH p a b x y) z=_
    rw [ad_left_BCH h h4,symmetricThird_BCH_left h h4]
    simp only [classThreeBCH,smul_add,S₀]
    abel
  have hr : classThreeBCH p a b x (classThreeBCH p a b y z) =
      S₀ + (a • (a • p x (p y z)) + (b • bchSymmetricThird p y z + b • bchSymmetricThird p x (y+z))) := by
    change x+classThreeBCH p a b y z+a • p x (classThreeBCH p a b y z)+
      b • bchSymmetricThird p x (classThreeBCH p a b y z)=_
    rw [ad_right_BCH h h4,symmetricThird_BCH_right h h4]
    simp only [classThreeBCH,smul_add,S₀]
    abel
  rw [hl,hr,associator_central_balance h a b hs]

theorem zero_left (a b : K) (x : A) : classThreeBCH p a b 0 x=x := by
  simp [classThreeBCH,bchSymmetricThird]

theorem zero_right (a b : K) (x : A) : classThreeBCH p a b x 0=x := by
  simp [classThreeBCH,bchSymmetricThird]

theorem neg_left (h : LieLaw p) (a b : K) (x : A) : classThreeBCH p a b (-x) x=0 := by
  simp [classThreeBCH,bchSymmetricThird,h.1]

theorem neg_right (h : LieLaw p) (a b : K) (x : A) : classThreeBCH p a b x (-x)=0 := by
  simp [classThreeBCH,bchSymmetricThird,h.1]

end ClassThreeBCH

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.ClassThreeBCH.associative

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
universe u
noncomputable section

variable {K A : Type u} [Field K] [AddCommGroup A] [Module K A]

theorem bch_half_twice (h₂ : (2:K)≠0) : 2*(2:K)⁻¹=1 :=
  mul_inv_cancel₀ h₂

theorem bch_half_square (h₂ : (2:K)≠0) (h₃ : (3:K)≠0) :
    (2:K)⁻¹*(2:K)⁻¹=3*(12:K)⁻¹ := by
  have h₁₂ : (12:K)≠0 := by
    have he : (12:K)=2*2*3 := by norm_num
    rw [he]
    exact mul_ne_zero (mul_ne_zero h₂ h₂) h₃
  field_simp [h₂,h₁₂]
  norm_num

@[ext] structure BCHGroup (p : A→ₗ[K]A→ₗ[K]A) (h : LieLaw p) (h4 : FourthZero p)
    (a b : K) (ha : a*a=3*b) where
  val : A

namespace BCHGroup
variable {p : A→ₗ[K]A→ₗ[K]A} {h : LieLaw p} {h4 : FourthZero p} {a b : K} {ha : a*a=3*b}

instance : Group (BCHGroup p h h4 a b ha) where
  one := ⟨0⟩
  mul x y := ⟨classThreeBCH p a b x.val y.val⟩
  inv x := ⟨-x.val⟩
  one_mul x := BCHGroup.ext (ClassThreeBCH.zero_left a b x.val)
  mul_one x := BCHGroup.ext (ClassThreeBCH.zero_right a b x.val)
  mul_assoc x y z := BCHGroup.ext (ClassThreeBCH.associative h h4 a b ha x.val y.val z.val)
  inv_mul_cancel x := BCHGroup.ext (ClassThreeBCH.neg_left h a b x.val)

def carrierEquiv : BCHGroup p h h4 a b ha ≃ A where
  toFun := BCHGroup.val
  invFun := BCHGroup.mk
  left_inv := fun _=>rfl
  right_inv := fun _=>rfl

theorem val_one : (1 : BCHGroup p h h4 a b ha).val=0 := rfl
theorem val_mul (x y : BCHGroup p h h4 a b ha) : (x*y).val=classThreeBCH p a b x.val y.val := rfl
theorem val_inv (x : BCHGroup p h h4 a b ha) : x⁻¹.val= -x.val := rfl

theorem val_pow (x : BCHGroup p h h4 a b ha) (n : ℕ) : (x^n).val=n • x.val := by
  induction n with
  | zero => rw [pow_zero,val_one,zero_nsmul]
  | succ n hn =>
    have e₁ : p (n • x.val) x.val=0 := by
      change (p.flip x.val) (n • x.val)=0
      rw [map_nsmul,LinearMap.flip_apply,h.1,nsmul_zero]
    have e₂ : p x.val (n • x.val)=0 := by simp [map_nsmul,h.1]
    rw [pow_succ,val_mul,hn,classThreeBCH,bchSymmetricThird,e₁,e₂,map_zero,map_zero,zero_add,smul_zero,
      smul_zero,add_zero,add_zero,succ_nsmul]

section Natural
variable {B : Type u} [AddCommGroup B] [Module K B]
variable {q : B→ₗ[K]B→ₗ[K]B} {hq : LieLaw q} {hq4 : FourthZero q}

def map (f : A→ₗ[K]B) (hf : ∀ x y,f (p x y)=q (f x) (f y)) :
    BCHGroup p h h4 a b ha →* BCHGroup q hq hq4 a b ha where
  toFun x := ⟨f x.val⟩
  map_one' := BCHGroup.ext (map_zero f)
  map_mul' x y := BCHGroup.ext (by
    change f (classThreeBCH p a b x.val y.val) = classThreeBCH q a b (f x.val) (f y.val)
    simp only [classThreeBCH,bchSymmetricThird,map_add,map_smul,hf])

theorem map_read (f : A→ₗ[K]B) (hf : ∀ x y,f (p x y)=q (f x) (f y))
    (x : BCHGroup p h h4 a b ha) : ((map (hq:=hq) (hq4:=hq4) f hf) x).val=f x.val := rfl

theorem map_injective (f : A→ₗ[K]B) (hf : ∀ x y,f (p x y)=q (f x) (f y)) (hi : Function.Injective f) :
    Function.Injective (map (h:=h) (h4:=h4) (ha:=ha) (hq:=hq) (hq4:=hq4) f hf) :=
  fun _ _ he=> BCHGroup.ext (hi (congrArg BCHGroup.val he))

end Natural
end BCHGroup

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.bch_half_square
#print axioms InvariantsUniversality.ActiveMiddle.BCHGroup.map_injective

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
universe u
noncomputable section

variable {K A : Type u} [Field K] [AddCommGroup A] [Module K A]
variable {p : A→ₗ[K]A→ₗ[K]A}

namespace ClassThreeBCH

theorem conj_right_bracket (h : LieLaw p) (h4 : FourthZero p) (a b : K) (x y : A) :
    p (classThreeBCH p a b x y) (-x)=p x y+a • p x (p x y) := by
  rw [ad_left_BCH h h4]
  simp only [map_neg,h.1,neg_zero,zero_add]
  rw [h.antisymmetric y x,h.antisymmetric (p x y) x,neg_neg,neg_neg]

theorem conj_symmetric (h : LieLaw p) (x y : A) :
    bchSymmetricThird p (x+y) (-x)=p x (p x y)+p x (p x y)+p y (p x y) := by
  have h₁ : p (x+y) (-x)=p x y := by
    simp only [map_add,LinearMap.add_apply,map_neg,h.1,zero_add]
    rw [h.antisymmetric y x,neg_neg]
  have h₂ : p (-x) (x+y)= -(p x y) := by rw [h.antisymmetric (-x) (x+y),h₁]
  rw [bchSymmetricThird,h₁,h₂]
  simp only [map_add,LinearMap.add_apply,map_neg,LinearMap.neg_apply,neg_neg]
  abel

theorem conjugation (h : LieLaw p) (h4 : FourthZero p) (a b : K) (ha : a*a=3*b) (x y : A) :
    classThreeBCH p a b (classThreeBCH p a b x y) (-x) =
      y+(2*a) • p x y+(2*a*a) • p x (p x y) := by
  change classThreeBCH p a b x y+ -x+a • p (classThreeBCH p a b x y) (-x)+
    b • bchSymmetricThird p (classThreeBCH p a b x y) (-x) = _
  rw [conj_right_bracket h h4,symmetricThird_BCH_left h h4,conj_symmetric h]
  have hL : classThreeBCH p a b x y+ -x+a • (p x y+a • p x (p x y))+
      b • (p x (p x y)+p x (p x y)+p y (p x y)) =
        y+(a+a) • p x y+(a*a+b+b+b) • p x (p x y) := by
    simp only [classThreeBCH,bchSymmetricThird,smul_add,add_smul,smul_smul]
    rw [h.antisymmetric y x,map_neg,smul_neg]
    abel
  rw [hL]
  have e₁ : a+a=2*a := by ring
  have e₂ : a*a+b+b+b=2*a*a := by rw [mul_assoc,ha]; ring
  rw [e₁,e₂]

theorem normalized_conjugation (h : LieLaw p) (h4 : FourthZero p) (a b : K)
    (ha : a*a=3*b) (hc : 2*a=1) (x y : A) :
    classThreeBCH p a b (classThreeBCH p a b x y) (-x) =
      y+p x y+a • p x (p x y) := by
  rw [conjugation h h4 a b ha,hc,one_mul,one_smul]

theorem normalized_commutator (h : LieLaw p) (h4 : FourthZero p) (a b : K)
    (ha : a*a=3*b) (hc : 2*a=1) (x y : A) :
    classThreeBCH p a b (classThreeBCH p a b (classThreeBCH p a b x y) (-x)) (-y) =
      p x y+a • p x (p x y)+a • p y (p x y) := by
  let v := y+p x y+a • p x (p x y)
  have hv : v-y∈square p := by
    have he : v-y=p x y+a • p x (p x y) := by dsimp [v]; abel
    rw [he]
    exact Submodule.add_mem _ (product_mem_square p _ _) (Submodule.smul_mem _ _ (product_mem_square p _ _))
  have hvz : p v (-y)=p y (p x y) := by
    have hh := (annihilator_test (rawRightTriple_annihilates (Or.inr h) h4 x x y) (-y)).1
    simp only [v,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,hh,smul_zero,add_zero]
    rw [map_neg,h.1,neg_zero,zero_add,map_neg,h.antisymmetric (p x y) y,neg_neg]
  have hsv : bchSymmetricThird p v (-y)=0 := by
    rw [symmetricThird_congr_square h h4 hv (show -y-(-y)∈square p by rw [sub_self]; exact Submodule.zero_mem _)]
    simp [bchSymmetricThird,h.1]
  rw [normalized_conjugation h h4 a b ha hc]
  change classThreeBCH p a b v (-y)=_
  rw [classThreeBCH,hvz,hsv,smul_zero,add_zero]
  dsimp [v]
  abel

end ClassThreeBCH

def leftGroupComm {G : Type u} [Group G] (x y : G) : G :=
  x*y*x⁻¹*y⁻¹

def GroupClassThreeWords (G : Type u) [Group G] : Prop :=
  ∀ w x y z : G,leftGroupComm (leftGroupComm (leftGroupComm w x) y) z=1

namespace BCHGroup
variable {h : LieLaw p} {h4 : FourthZero p} {a b : K} {ha : a*a=3*b}

theorem val_commutator (hc : 2*a=1) (x y : BCHGroup p h h4 a b ha) :
    (leftGroupComm x y).val=p x.val y.val+a • p x.val (p x.val y.val)+a • p y.val (p x.val y.val) :=
  ClassThreeBCH.normalized_commutator h h4 a b ha hc x.val y.val

theorem commutator_in_square (hc : 2*a=1) (x y : BCHGroup p h h4 a b ha) :
    (leftGroupComm x y).val∈square p := by
  rw [val_commutator hc]
  exact Submodule.add_mem _ (Submodule.add_mem _ (product_mem_square p _ _)
    (Submodule.smul_mem _ _ (product_mem_square p _ _))) (Submodule.smul_mem _ _ (product_mem_square p _ _))

theorem val_commutator_of_left_square (hc : 2*a=1) (x y : BCHGroup p h h4 a b ha)
    (hx : x.val∈square p) : (leftGroupComm x y).val=p x.val y.val := by
  have hA := square_left_annihilates (Or.inr h) h4 hx y.val
  rw [val_commutator hc,(annihilator_test hA x.val).2,(annihilator_test hA y.val).2,smul_zero,add_zero,add_zero]

theorem val_commutator_of_right_square (hc : 2*a=1) (x y : BCHGroup p h h4 a b ha)
    (hy : y.val∈square p) : (leftGroupComm x y).val=p x.val y.val := by
  have hA := square_right_annihilates (Or.inr h) h4 hy x.val
  rw [val_commutator hc,(annihilator_test hA x.val).2,(annihilator_test hA y.val).2,smul_zero,add_zero,add_zero]

theorem commutator_iff_original_bracket (hc : 2*a=1) (x y : BCHGroup p h h4 a b ha) :
    leftGroupComm x y=1 ↔ p x.val y.val=0 := by
  constructor
  · intro hxy
    have he : p x.val y.val+a • p x.val (p x.val y.val)+a • p y.val (p x.val y.val)=0 :=
      (val_commutator hc x y).symm.trans (congrArg BCHGroup.val hxy)
    have hAnn₁ := rawRightTriple_annihilates (Or.inr h) h4 x.val x.val y.val
    have hAnn₂ := rawRightTriple_annihilates (Or.inr h) h4 y.val x.val y.val
    have hX := congrArg (p x.val) he
    have hY := congrArg (p y.val) he
    simp only [map_add,map_smul,map_zero,(annihilator_test hAnn₁ _).2,(annihilator_test hAnn₂ _).2,smul_zero,add_zero]
      at hX hY
    rwa [hX,hY,smul_zero,add_zero,add_zero] at he
  · intro hp
    apply BCHGroup.ext
    rw [val_commutator hc,hp,map_zero,map_zero,smul_zero,add_zero,add_zero]
    rfl

theorem cubic_commutator_read (hc : 2*a=1) (w x y : BCHGroup p h h4 a b ha) :
    (leftGroupComm (leftGroupComm w x) y).val=p (p w.val x.val) y.val := by
  rw [val_commutator_of_left_square hc _ _ (commutator_in_square hc w x),val_commutator hc]
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    (annihilator_test (rawRightTriple_annihilates (Or.inr h) h4 w.val w.val x.val) y.val).1,
    (annihilator_test (rawRightTriple_annihilates (Or.inr h) h4 x.val w.val x.val) y.val).1,smul_zero,add_zero]

theorem classThreeWords (hc : 2*a=1) : GroupClassThreeWords (BCHGroup p h h4 a b ha) := by
  intro w x y z
  apply (commutator_iff_original_bracket hc _ _).mpr
  rw [cubic_commutator_read hc]
  exact h4 w.val x.val y.val z.val

end BCHGroup

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.BCHGroup.commutator_iff_original_bracket
#print axioms InvariantsUniversality.ActiveMiddle.BCHGroup.classThreeWords

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
universe u
variable {q : ℕ} [Fact q.Prime]

abbrev LazardField (q : ℕ) := ULift.{u} (ZMod q)

theorem zmod_two_ne_zero_of_three_lt (hq : 3<q) : (2:ZMod q)≠0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff 2 q).mp hz
  have hh := Nat.le_of_dvd (by decide : 0<2) hd
  omega

theorem zmod_three_ne_zero_of_three_lt (hq : 3<q) : (3:ZMod q)≠0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff 3 q).mp hz
  exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide : 0<3) hd)

theorem lazardField_two_ne_zero (hq : 3<q) : (2:LazardField.{u} q)≠0 :=
  fun h=>zmod_two_ne_zero_of_three_lt hq (congrArg ULift.down h)

theorem lazardField_three_ne_zero (hq : 3<q) : (3:LazardField.{u} q)≠0 :=
  fun h=>zmod_three_ne_zero_of_three_lt hq (congrArg ULift.down h)

theorem lazardField_val_cast (c : LazardField.{u} q) : (c.down.val:LazardField.{u} q)=c :=
  ULift.ext (ZMod.natCast_zmod_val c.down)

theorem lazardField_char_zero (q : ℕ) : (q:LazardField.{u} q)=0 :=
  ULift.ext (ZMod.natCast_self q)

theorem primeScalarVal_add (r s : LazardField.{u} q) :
    (r+s).down.val=(r.down.val+s.down.val)%q := by
  change (r.down+s.down).val=_
  calc
    _ = ((r.down.val+s.down.val:ℕ):ZMod q).val := by
      rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    _ = _ := ZMod.val_natCast q _

theorem primeScalarVal_mul (r s : LazardField.{u} q) :
    (r*s).down.val=(r.down.val*s.down.val)%q := by
  change (r.down*s.down).val=_
  calc
    _ = ((r.down.val*s.down.val:ℕ):ZMod q).val := by
      rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    _ = _ := ZMod.val_natCast q _

theorem torsion_nsmul_mod {A : Type u} [AddCommGroup A] (q : ℕ) (hp : ∀ x : A,q • x=0)
    (n : ℕ) (x : A) : (n%q) • x=n • x := by
  suffices (n%q+n/q*q) • x=n • x by
    rwa [add_nsmul,mul_nsmul,hp,add_zero] at this
  rw [Nat.mod_add_div']

@[instance_reducible] def lazardFieldModuleOfExponent {A : Type u} [AddCommGroup A] (hp : ∀ x : A,q • x=0) :
    Module (LazardField.{u} q) A where
  smul c x := c.down.val • x
  smul_zero _ := nsmul_zero _
  smul_add _ _ _ := nsmul_add _ _ _
  zero_smul x := by
    change (0:ZMod q).val • x=0
    rw [ZMod.val_zero,zero_nsmul]
  one_smul x := by
    change (1:ZMod q).val • x=x
    rw [←Nat.cast_one,ZMod.val_natCast,torsion_nsmul_mod q hp,one_nsmul]
  add_smul a b x := by
    change (a+b).down.val • x=a.down.val • x+b.down.val • x
    rw [primeScalarVal_add,torsion_nsmul_mod q hp,add_nsmul]
  mul_smul a b x := by
    change (a*b).down.val • x=a.down.val • (b.down.val • x)
    rw [primeScalarVal_mul,torsion_nsmul_mod q hp,mul_nsmul']

end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.lazardFieldModuleOfExponent

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
universe u
noncomputable section

variable {q : ℕ} [Fact q.Prime]

variable {A : Type u} [AddCommGroup A] [Module (LazardField.{u} q) A]

abbrev PrimeLazardGroup (hq : 3<q) (p : A→ₗ[LazardField.{u} q]A→ₗ[LazardField.{u} q]A)
    (h : LieLaw p) (h4 : FourthZero p) :=
  BCHGroup p h h4 (2:LazardField.{u} q)⁻¹ (12:LazardField.{u} q)⁻¹
    (bch_half_square (lazardField_two_ne_zero hq) (lazardField_three_ne_zero hq))

variable {p : A→ₗ[LazardField.{u} q]A→ₗ[LazardField.{u} q]A} {h : LieLaw p} {h4 : FourthZero p}
variable {a b : LazardField.{u} q} {ha : a*a=3*b}

theorem BCHGroup.val_primeScalarPower (x : BCHGroup p h h4 a b ha) (c : LazardField.{u} q) :
    (x^c.down.val).val=c • x.val := by
  rw [BCHGroup.val_pow,←Nat.cast_smul_eq_nsmul (LazardField.{u} q),lazardField_val_cast]

theorem BCHGroup.prime_exponent (x : BCHGroup p h h4 a b ha) : x^q=1 := by
  apply BCHGroup.ext
  rw [BCHGroup.val_pow,BCHGroup.val_one,←Nat.cast_smul_eq_nsmul (LazardField.{u} q),lazardField_char_zero,zero_smul]

theorem PrimeLazardGroup_classThree (hq : 3<q) :
    GroupClassThreeWords (PrimeLazardGroup hq p h h4) :=
  BCHGroup.classThreeWords (bch_half_twice (lazardField_two_ne_zero hq))

def groupCubicRight {G : Type u} [Group G] (x y z : G) : G :=
  leftGroupComm x (leftGroupComm y z)

def lazardWordBracket {G : Type u} [Group G] (a : LazardField.{u} q) (x y : G) : G :=
  leftGroupComm x y*(groupCubicRight x x y)^(-a).down.val*(groupCubicRight y x y)^(-a).down.val

def lazardWordAdd {G : Type u} [Group G] (a b : LazardField.{u} q) (x y : G) : G :=
  x*y*(lazardWordBracket a x y)^(-a).down.val*
    (groupCubicRight x x y)^(a*a-b).down.val*(groupCubicRight y x y)^(a*a+b).down.val

namespace BCHGroup

theorem val_cubicRight (hc : 2*a=1) (x y z : BCHGroup p h h4 a b ha) :
    (groupCubicRight x y z).val=p x.val (p y.val z.val) := by
  rw [groupCubicRight,val_commutator_of_right_square hc _ _ (commutator_in_square hc y z),val_commutator hc]
  simp only [map_add,map_smul,
    (annihilator_test (rawRightTriple_annihilates (Or.inr h) h4 y.val y.val z.val) x.val).2,
    (annihilator_test (rawRightTriple_annihilates (Or.inr h) h4 z.val y.val z.val) x.val).2,smul_zero,add_zero]

theorem cubicRight_annihilates (hc : 2*a=1) (x y z : BCHGroup p h h4 a b ha) :
    (groupCubicRight x y z).val∈annihilator p := by
  rw [val_cubicRight hc]
  exact rawRightTriple_annihilates (Or.inr h) h4 _ _ _

theorem primeScalarCubic_annihilates (hc : 2*a=1) (x y z : BCHGroup p h h4 a b ha) (c : LazardField.{u} q) :
    ((groupCubicRight x y z)^c.down.val).val∈annihilator p := by
  rw [val_primeScalarPower]
  exact Submodule.smul_mem _ _ (cubicRight_annihilates hc x y z)

theorem val_mul_annihilator_right (x y : BCHGroup p h h4 a b ha) (hy : y.val∈annihilator p) :
    (x*y).val=x.val+y.val := by
  simp only [val_mul,classThreeBCH,bchSymmetricThird,(annihilator_test hy x.val).1,
    (annihilator_test hy x.val).2,map_zero,smul_zero,add_zero]

theorem val_lazardWordBracket (hc : 2*a=1) (x y : BCHGroup p h h4 a b ha) :
    (lazardWordBracket a x y).val=p x.val y.val := by
  rw [lazardWordBracket,val_mul_annihilator_right _ _ (primeScalarCubic_annihilates hc y x y (-a)),
    val_mul_annihilator_right _ _ (primeScalarCubic_annihilates hc x x y (-a)),val_commutator hc]
  rw [val_primeScalarPower,val_primeScalarPower,val_cubicRight hc,val_cubicRight hc,neg_smul,neg_smul]
  abel

theorem val_bch_mul_bracket_correction (hc : 2*a=1) (x y : BCHGroup p h h4 a b ha) :
    (x*y*(lazardWordBracket a x y)^(-a).down.val).val =
      x.val+y.val+(b-a*a) • p x.val (p x.val y.val)+ (-(b+a*a)) • p y.val (p x.val y.val) := by
  let v := classThreeBCH p a b x.val y.val
  let z := (-a) • p x.val y.val
  have hz : z∈square p := Submodule.smul_mem _ _ (product_mem_square p _ _)
  have hB : p v z=(-a) • (p x.val (p x.val y.val)+p y.val (p x.val y.val)) := by
    change p v ((-a) • p x.val y.val)=_
    rw [map_smul]
    congr 1
    rw [ClassThreeBCH.ad_left_BCH h h4,h.1,smul_zero,add_zero]
  have hS : bchSymmetricThird p v z=0 := by
    rw [ClassThreeBCH.symmetricThird_congr_square h h4 (show v-v∈square p by rw [sub_self]; exact Submodule.zero_mem _)
      (show z-0∈square p by rw [sub_zero]; exact hz)]
    simp [bchSymmetricThird]
  rw [val_mul,val_mul,val_primeScalarPower,val_lazardWordBracket hc]
  change classThreeBCH p a b v z=_
  rw [classThreeBCH,hB,hS,smul_zero,add_zero]
  simp only [v,z,classThreeBCH,bchSymmetricThird,smul_add,sub_smul,neg_smul,add_smul]
  rw [h.antisymmetric y.val x.val,map_neg,smul_neg]
  simp only [smul_neg,smul_smul]
  abel

theorem val_lazardWordAdd (hc : 2*a=1) (x y : BCHGroup p h h4 a b ha) :
    (lazardWordAdd a b x y).val=x.val+y.val := by
  rw [lazardWordAdd,val_mul_annihilator_right _ _ (primeScalarCubic_annihilates hc y x y (a*a+b)),
    val_mul_annihilator_right _ _ (primeScalarCubic_annihilates hc x x y (a*a-b))]
  rw [val_bch_mul_bracket_correction hc,val_primeScalarPower,val_primeScalarPower,val_cubicRight hc,val_cubicRight hc]
  simp only [sub_smul,neg_smul,add_smul]
  abel

end BCHGroup

theorem lazardWordBracket_map {G H : Type u} [Group G] [Group H]
    (f : G→*H) (a : LazardField.{u} q) (x y : G) :
    f (lazardWordBracket a x y)=lazardWordBracket a (f x) (f y) := by
  simp only [lazardWordBracket,groupCubicRight,leftGroupComm,map_mul,map_inv,map_pow]

theorem lazardWordAdd_map {G H : Type u} [Group G] [Group H]
    (f : G→*H) (a b : LazardField.{u} q) (x y : G) :
    f (lazardWordAdd a b x y)=lazardWordAdd a b (f x) (f y) := by
  simp only [lazardWordAdd,groupCubicRight,leftGroupComm,map_mul,map_inv,map_pow,lazardWordBracket_map]

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.BCHGroup.prime_exponent
#print axioms InvariantsUniversality.ActiveMiddle.BCHGroup.val_lazardWordBracket
#print axioms InvariantsUniversality.ActiveMiddle.BCHGroup.val_lazardWordAdd

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open scoped commutatorElement
universe u

variable {G : Type u} [Group G]

theorem leftGroupComm_eq (x y : G) : leftGroupComm x y=⁅x,y⁆ := rfl

namespace LazardReverse

theorem tripleLeft_central (h : GroupClassThreeWords G) (x y z : G) :
    ∀ w,Commute ⁅⁅x,y⁆,z⁆ w :=
  fun w=>commutatorElement_eq_one_iff_commute.mp (h x y z w)

theorem derived_element_comm_central (h : GroupClassThreeWords G)
    {d : G} (hd : d∈commutator G) (x : G) : ∀ z,Commute ⁅d,x⁆ z := by
  rw [commutator_eq_closure] at hd
  refine Subgroup.closure_induction (p:=fun d _=>∀ z,Commute ⁅d,x⁆ z) ?_ ?_ ?_ ?_ hd
  · rintro _ ⟨a,b,rfl⟩
    exact tripleLeft_central h a b x
  · intro z
    rw [commutatorElement_one_left]
    exact Commute.one_left z
  · intro a b _ _ ha hb z
    have he : a*⁅b,x⁆*a⁻¹=⁅b,x⁆ := by simpa only [inv_inv] using (hb a).symm.inv_left.inv_mul_cancel
    rw [commutatorElement_mul_left_eq_conj_mul,he]
    exact (hb z).mul_left (ha z)
  · intro a _ ha z
    rw [commutatorElement_inv_left,←commutatorElement_inv a x,(ha a).inv_left.symm.inv_mul_cancel]
    exact (ha z).inv_left

theorem comm_of_right_derived_central (h : GroupClassThreeWords G)
    (x : G) {d : G} (hd : d∈commutator G) : ∀ z,Commute ⁅x,d⁆ z :=
  fun z=> (commutatorElement_inv d x) ▸ (derived_element_comm_central h hd x z).inv_left

def rightProbeOfDerived (h : GroupClassThreeWords G)
    (d : commutator G) : G→*G where
  toFun x := ⁅(d:G),x⁆
  map_one' := commutatorElement_one_right _
  map_mul' x y := by
    have he : x*⁅(d:G),y⁆*x⁻¹=⁅(d:G),y⁆ := by
      simpa only [inv_inv] using (derived_element_comm_central h d.property y x).symm.inv_left.inv_mul_cancel
    calc
      _ = ⁅(d:G),x⁆*(x*⁅(d:G),y⁆*x⁻¹) := by
        simp only [commutatorElement_mul_right_eq_mul_conj,mul_assoc]
      _ = _ := by rw [he]

theorem derived_elements_commute (h : GroupClassThreeWords G)
    {d e : G} (hd : d∈commutator G) (he : e∈commutator G) : Commute d e := by
  let f := rightProbeOfDerived h ⟨d,hd⟩
  apply commutatorElement_eq_one_iff_commute.mp
  change f e=1
  rw [commutator_eq_closure] at he
  refine Subgroup.closure_induction (p:=fun e _=>f e=1) ?_ (map_one f) ?_ ?_ he
  · rintro _ ⟨x,y,rfl⟩
    rw [map_commutatorElement]
    exact (derived_element_comm_central h hd x (f y)).commutator_eq
  · intro x y _ _ hx hy
    rw [map_mul,hx,hy,mul_one]
  · intro x _ hx
    rw [map_inv,hx,inv_one]

theorem derived_comm_central_three (h : GroupClassThreeWords G) :
    ∀ {d : G}, d∈⁅commutator G,(⊤ : Subgroup G)⁆ → ∀ z,Commute d z := by
  intro d hd
  rw [Subgroup.commutator_def] at hd
  refine Subgroup.closure_induction (p:=fun d _=>∀ z,Commute d z) ?_ ?_ ?_ ?_ hd
  · rintro _ ⟨x,hx,y,_,rfl⟩
    exact derived_element_comm_central h hx y
  · exact Commute.one_left
  · intro x y _ _ hx hy z
    exact (hx z).mul_left (hy z)
  · intro x _ hx z
    exact (hx z).inv_left

theorem lower_generator_comm_mem (x y : G) : ⁅x,y⁆ ∈ commutator G :=
  Subgroup.commutator_mem_commutator (H₁:=(⊤ : Subgroup G)) (H₂:=⊤) trivial trivial

theorem third_word_mem_derived (x y z : G) : ⁅x,⁅y,z⁆⁆∈commutator G :=
  lower_generator_comm_mem x _

theorem comm_mul_left_with_cubic (a b c : G) :
    ⁅a*b,c⁆ = ⁅a,⁅b,c⁆⁆ * ⁅b,c⁆ * ⁅a,c⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul,←conj_eq_commutatorElement_mul]
  rfl

theorem comm_mul_right_with_cubic (a b c : G) :
    ⁅a,b*c⁆ = ⁅a,b⁆ * (⁅b,⁅a,c⁆⁆ * ⁅a,c⁆) := by
  have he : b * ⁅a,c⁆ * b⁻¹= ⁅b,⁅a,c⁆⁆ * ⁅a,c⁆ := by
    rw [←conj_eq_commutatorElement_mul]
    rfl
  calc
    _ = ⁅a,b⁆ * (b * ⁅a,c⁆ * b⁻¹) := by simp only [commutatorElement_mul_right_eq_mul_conj,mul_assoc]
    _ = _ := by rw [he]

theorem comm_mul_left_central_factor (x y z : G) (h : Commute x ⁅y,z⁆) :
    ⁅x*y,z⁆ = ⁅y,z⁆ * ⁅x,z⁆ := by
  rw [comm_mul_left_with_cubic,h.commutator_eq,one_mul]

theorem comm_mul_right_central_factor (x y z : G) (h : Commute y ⁅x,z⁆) :
    ⁅x,y*z⁆ = ⁅x,y⁆ * ⁅x,z⁆ := by
  rw [comm_mul_right_with_cubic,h.commutator_eq,one_mul]

@[instance_reducible] def d2Power_as_group (h : GroupClassThreeWords G) : CommGroup (commutator G) :=
  { (inferInstance : Group (commutator G)) with
    mul_comm x y := Subtype.ext (derived_elements_commute h x.property y.property).eq }

end LazardReverse

end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.derived_elements_commute
#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.derived_comm_central_three

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle.LazardReverse
open scoped commutatorElement
universe u

variable {G : Type u} [Group G]

abbrev rawCubic (x y z : G) : G := ⁅x,⁅y,z⁆⁆

theorem rawCubic_central (h : GroupClassThreeWords G) (x y z v : G) :
    Commute (rawCubic x y z) v :=
  comm_of_right_derived_central h x (lower_generator_comm_mem y z) v

theorem comm_right_mul_of_derived (h : GroupClassThreeWords G) (x y : G)
    {d : G} (hd : d∈commutator G) :
    ⁅x,y*d⁆ = ⁅x,y⁆ * ⁅x,d⁆ :=
  comm_mul_right_central_factor x y d (comm_of_right_derived_central h x hd y).symm

theorem comm_left_mul_of_derived_right (h : GroupClassThreeWords G) (x y : G)
    {d : G} (hd : d∈commutator G) :
    ⁅x*y,d⁆ = ⁅x,d⁆ * ⁅y,d⁆ := by
  rw [comm_mul_left_central_factor x y d (comm_of_right_derived_central h y hd x).symm]
  exact (comm_of_right_derived_central h y hd ⁅x,d⁆).eq

theorem comm_right_inv_of_derived (h : GroupClassThreeWords G) (x : G)
    {d : G} (hd : d∈commutator G) : ⁅x,d⁻¹⁆= ⁅x,d⁆⁻¹ := by
  rw [commutatorElement_inv_right,←commutatorElement_inv x d]
  exact ((comm_of_right_derived_central h x hd d).inv_left.symm).inv_mul_cancel

theorem triple_mul₁ (h : GroupClassThreeWords G) (x x' y z : G) :
    rawCubic (x*x') y z=rawCubic x y z*rawCubic x' y z :=
  comm_left_mul_of_derived_right h x x' (lower_generator_comm_mem y z)

theorem triple_mul₂ (h : GroupClassThreeWords G) (x y y' z : G) :
    rawCubic x (y*y') z=rawCubic x y z*rawCubic x y' z := by
  change ⁅x,⁅y*y',z⁆⁆=_
  rw [comm_mul_left_with_cubic,comm_right_mul_of_derived h _ _ (lower_generator_comm_mem y z),
    comm_right_mul_of_derived h _ _ (lower_generator_comm_mem y' z)]
  rw [(rawCubic_central h y y' z x).symm.commutator_eq,one_mul]
  exact (rawCubic_central h x y' z (rawCubic x y z)).eq

theorem triple_mul₃ (h : GroupClassThreeWords G) (x y z z' : G) :
    rawCubic x y (z*z')=rawCubic x y z*rawCubic x y z' := by
  change ⁅x,⁅y,z*z'⁆⁆=_
  rw [comm_mul_right_with_cubic,←mul_assoc,
    comm_right_mul_of_derived h _ _ (lower_generator_comm_mem y z'),
    comm_right_mul_of_derived h _ _ (third_word_mem_derived z y z')]
  rw [(rawCubic_central h z y z' x).symm.commutator_eq,mul_one]

theorem triple_inv₁ (h : GroupClassThreeWords G) (x y z : G) :
    rawCubic x⁻¹ y z=(rawCubic x y z)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [←triple_mul₁ h,mul_inv_cancel]
  exact commutatorElement_one_left _

theorem triple_skew_last (h : GroupClassThreeWords G) (x y z : G) :
    rawCubic x z y=(rawCubic x y z)⁻¹ := by
  unfold rawCubic
  rw [←commutatorElement_inv y z,comm_right_inv_of_derived h x (lower_generator_comm_mem y z)]

theorem triple_conj₁ (h : GroupClassThreeWords G) (x y z w : G) :
    rawCubic (w*x*w⁻¹) y z=rawCubic x y z := by
  rw [triple_mul₁ h,triple_mul₁ h,triple_inv₁ h]
  simpa only [inv_inv] using ((rawCubic_central h w y z (rawCubic x y z)).inv_left).inv_mul_cancel

theorem triple_jacobi (h : GroupClassThreeWords G) (x y z : G) :
    rawCubic x y z*rawCubic y z x*rawCubic z x y=1 := by
  have hh := commutatorElement_conj_commutatorElement_mul x y z
  change rawCubic (x*y*x⁻¹) z x * rawCubic (z*x*z⁻¹) y z * rawCubic (y*z*y⁻¹) x y=1 at hh
  simp only [triple_conj₁ h] at hh
  rw [(rawCubic_central h x y z (rawCubic y z x)).eq]
  exact hh

theorem triple_of_first_derived (h : GroupClassThreeWords G) {x : G} (hx : x∈commutator G) (y z : G) :
    rawCubic x y z=1 :=
  (derived_elements_commute h hx (lower_generator_comm_mem y z)).commutator_eq

theorem triple_of_second_derived (h : GroupClassThreeWords G) (x : G) {y : G} (hy : y∈commutator G) (z : G) :
    rawCubic x y z=1 :=
  (derived_element_comm_central h hy z x).symm.commutator_eq

theorem triple_of_third_derived (h : GroupClassThreeWords G) (x y : G) {z : G} (hz : z∈commutator G) :
    rawCubic x y z=1 :=
  (comm_of_right_derived_central h y hz x).symm.commutator_eq

end InvariantsUniversality.ActiveMiddle.LazardReverse

#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.triple_jacobi

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle.LazardReverse
open scoped commutatorElement
universe u
noncomputable section

variable {G : Type u} [Group G] [Fact (GroupClassThreeWords G)]
variable {q : ℕ} [Fact q.Prime]

def GroupExponentDivides (G : Type u) [Group G] (q : ℕ) : Prop := ∀ x : G,x^q=1

abbrev LazardDerivedAdd (G : Type u) [Group G] := Additive ↥(commutator G)

scoped instance derivedAddGroup : AddCommGroup (LazardDerivedAdd G) :=
  let _ := d2Power_as_group (Fact.out : GroupClassThreeWords G)
  (inferInstance : AddCommGroup (Additive ↥(commutator G)))

def derivedValue (x : LazardDerivedAdd G) : G := x.toMul.val

omit [Fact (GroupClassThreeWords G)] in
theorem derivedValue_injective : Function.Injective (@derivedValue G _) :=
  fun _ _ h=>Subtype.ext h

omit [Fact (GroupClassThreeWords G)] in
theorem derivedValue_add (x y : LazardDerivedAdd G) : derivedValue (x+y)=derivedValue x*derivedValue y := rfl
omit [Fact (GroupClassThreeWords G)] in
theorem derivedValue_neg (x : LazardDerivedAdd G) : derivedValue (-x)=(derivedValue x)⁻¹ := rfl
omit [Fact (GroupClassThreeWords G)] in
theorem derivedValue_zero : derivedValue (0 : LazardDerivedAdd G)=1 := rfl

omit [Fact (GroupClassThreeWords G)] in
theorem derivedValue_nsmul (n : ℕ) (x : LazardDerivedAdd G) :
    derivedValue (n • x) = (derivedValue x)^n := rfl

omit [Fact (GroupClassThreeWords G)] in
theorem derivedValue_mem (x : LazardDerivedAdd G) : derivedValue x∈commutator G :=
  x.toMul.property

scoped instance derivedFieldModule [Fact (GroupExponentDivides G q)] :
    Module (LazardField.{u} q) (LazardDerivedAdd G) :=
  lazardFieldModuleOfExponent (q:=q) (fun x=>derivedValue_injective
    ((derivedValue_nsmul q x).trans ((Fact.out : GroupExponentDivides G q) (derivedValue x))))

theorem derivedValue_smul [Fact (GroupExponentDivides G q)] (c : LazardField.{u} q) (x : LazardDerivedAdd G) :
    derivedValue (c • x)=(derivedValue x)^c.down.val := derivedValue_nsmul _ _

def cAdd (x y : G) : LazardDerivedAdd G :=
  Additive.ofMul ⟨⁅x,y⁆,lower_generator_comm_mem x y⟩

abbrev tAdd (x y z : G) : LazardDerivedAdd G := cAdd x ⁅y,z⁆

omit [Fact (GroupClassThreeWords G)] in
theorem cAdd_value (x y : G) : derivedValue (cAdd x y)=⁅x,y⁆ := rfl
omit [Fact (GroupClassThreeWords G)] in
theorem tAdd_value (x y z : G) : derivedValue (tAdd x y z)=rawCubic x y z := rfl

omit [Fact (GroupClassThreeWords G)] in
theorem cAdd_skew (x y : G) : cAdd y x= -cAdd x y :=
  derivedValue_injective (commutatorElement_inv x y).symm

omit [Fact (GroupClassThreeWords G)] in
theorem cAdd_self (x : G) : cAdd x x=0 :=
  derivedValue_injective (commutatorElement_self x)

omit [Fact (GroupClassThreeWords G)] in
theorem cAdd_one₁ (x : G) : cAdd 1 x=0 :=
  derivedValue_injective (commutatorElement_one_left x)

omit [Fact (GroupClassThreeWords G)] in
theorem cAdd_one₂ (x : G) : cAdd x 1=0 :=
  derivedValue_injective (commutatorElement_one_right x)

theorem cAdd_mul₁ (x y z : G) : cAdd (x*y) z=cAdd x z+cAdd y z+tAdd x y z := by
  apply derivedValue_injective
  rw [cAdd_value,derivedValue_add,derivedValue_add,cAdd_value,cAdd_value,tAdd_value,
    comm_mul_left_with_cubic]
  have hh := rawCubic_central (Fact.out : GroupClassThreeWords G) x y z (⁅y,z⁆*⁅x,z⁆)
  rw [mul_assoc,hh.eq]
  rw [(derived_elements_commute (Fact.out : GroupClassThreeWords G)
    (lower_generator_comm_mem y z) (lower_generator_comm_mem x z)).eq]

theorem cAdd_mul₂ (x y z : G) : cAdd x (y*z)=cAdd x y+cAdd x z+tAdd y x z := by
  apply derivedValue_injective
  rw [cAdd_value,derivedValue_add,derivedValue_add,cAdd_value,cAdd_value,tAdd_value,
    comm_mul_right_with_cubic,mul_assoc]
  rw [(rawCubic_central (Fact.out : GroupClassThreeWords G) y x z ⁅x,z⁆).eq]

theorem tAdd_central (x y z : G) (v : G) : Commute (derivedValue (tAdd x y z)) v :=
  rawCubic_central (Fact.out : GroupClassThreeWords G) x y z v

theorem tAdd_mul₁ (x x' y z : G) : tAdd (x*x') y z=tAdd x y z+tAdd x' y z :=
  derivedValue_injective (triple_mul₁ (Fact.out : GroupClassThreeWords G) x x' y z)

theorem tAdd_mul₂ (x y y' z : G) : tAdd x (y*y') z=tAdd x y z+tAdd x y' z :=
  derivedValue_injective (triple_mul₂ (Fact.out : GroupClassThreeWords G) x y y' z)

theorem tAdd_mul₃ (x y z z' : G) : tAdd x y (z*z')=tAdd x y z+tAdd x y z' :=
  derivedValue_injective (triple_mul₃ (Fact.out : GroupClassThreeWords G) x y z z')

theorem tAdd_skew_last (x y z : G) : tAdd x z y = -tAdd x y z :=
  derivedValue_injective (triple_skew_last (Fact.out : GroupClassThreeWords G) x y z)

theorem tAdd_jacobi (x y z : G) : tAdd x y z+tAdd y z x+tAdd z x y=0 :=
  derivedValue_injective (triple_jacobi (Fact.out : GroupClassThreeWords G) x y z)

theorem tAdd_jacobi_rearranged (x y z : G) : tAdd y x z=tAdd x y z+tAdd z x y := by
  have h := tAdd_jacobi x y z
  rw [tAdd_skew_last y x z] at h
  have e : tAdd x y z+tAdd z x y-tAdd y x z=0 := by
    calc
      _ = tAdd x y z + -tAdd y x z + tAdd z x y := by abel
      _ =0 := h
  exact (sub_eq_zero.mp e).symm

theorem tAdd_left_derived {x : G} (hx : x∈commutator G) (y z : G) : tAdd x y z=0 :=
  derivedValue_injective (triple_of_first_derived (Fact.out : GroupClassThreeWords G) hx y z)

theorem tAdd_middle_derived (x : G) {y : G} (hy : y∈commutator G) (z : G) : tAdd x y z=0 :=
  derivedValue_injective (triple_of_second_derived (Fact.out : GroupClassThreeWords G) x hy z)

theorem tAdd_right_derived (x y : G) {z : G} (hz : z∈commutator G) : tAdd x y z=0 :=
  derivedValue_injective (triple_of_third_derived (Fact.out : GroupClassThreeWords G) x y hz)

omit [Fact (GroupClassThreeWords G)] in
theorem tAdd_last_same (x y : G) : tAdd x y y=0 := by
  unfold tAdd
  rw [commutatorElement_self,cAdd_one₂]

end
end InvariantsUniversality.ActiveMiddle.LazardReverse

#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.cAdd_mul₁
#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.derivedFieldModule

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle.LazardReverse
open scoped commutatorElement
universe u
noncomputable section

variable {G : Type u} [Group G] [Fact (GroupClassThreeWords G)]
variable {q : ℕ} [Fact q.Prime] [Fact (GroupExponentDivides G q)]

def commOnDerivedAddMonoid (x : G) : LazardDerivedAdd G→+LazardDerivedAdd G where
  toFun d := cAdd x (derivedValue d)
  map_zero' := cAdd_one₂ x
  map_add' d e := by
    apply derivedValue_injective
    rw [cAdd_value,derivedValue_add,derivedValue_add,cAdd_value,cAdd_value,
      comm_right_mul_of_derived (Fact.out : GroupClassThreeWords G) x _ (derivedValue_mem e)]

def commOnDerived (x : G) : LazardDerivedAdd G→ₗ[LazardField.{u} q]LazardDerivedAdd G where
  toAddHom := commOnDerivedAddMonoid x
  map_smul' c d := by
    change (commOnDerivedAddMonoid x) (c.down.val • d)=c.down.val • (commOnDerivedAddMonoid x) d
    exact map_nsmul _ _ _

theorem commOnDerived_read (x : G) (d : LazardDerivedAdd G) : commOnDerived (q:=q) x d=cAdd x (derivedValue d) := rfl

theorem commOnDerived_cAdd (x y z : G) : commOnDerived (q:=q) x (cAdd y z)=tAdd x y z := rfl

theorem commOnDerived_tAdd (x y z w : G) : commOnDerived (q:=q) x (tAdd y z w)=0 :=
  derivedValue_injective ((tAdd_central y z w x).symm.commutator_eq)

theorem commOnDerived_mul (x y : G) (d : LazardDerivedAdd G) :
    commOnDerived (q:=q) (x*y) d=commOnDerived (q:=q) x d+commOnDerived (q:=q) y d :=
  derivedValue_injective (comm_left_mul_of_derived_right (Fact.out : GroupClassThreeWords G) x y (derivedValue_mem d))

theorem commOnDerived_derived (x : G) (h : x∈commutator G) (d : LazardDerivedAdd G) : commOnDerived (q:=q) x d=0 :=
  derivedValue_injective ((derived_elements_commute (Fact.out : GroupClassThreeWords G) h (derivedValue_mem d)).commutator_eq)

def addCorrection (a b : LazardField.{u} q) (x y : G) : LazardDerivedAdd G :=
  (-a) • cAdd x y+(2*a*a-b) • tAdd x x y+(2*a*a+b) • tAdd y x y

def reverseAdd (a b : LazardField.{u} q) (x y : G) : G := x*y*derivedValue (addCorrection a b x y)

theorem commOnDerived_addCorrection (a b : LazardField.{u} q) (x y z : G) :
    commOnDerived (q:=q) x (addCorrection a b y z)=(-a) • tAdd x y z := by
  rw [addCorrection,map_add,map_add,map_smul,map_smul,map_smul,commOnDerived_cAdd,
    commOnDerived_tAdd,commOnDerived_tAdd,smul_zero,smul_zero,add_zero,add_zero]

theorem correction_of_commute (a b : LazardField.{u} q) {x y : G} (h : Commute x y) :
    addCorrection a b x y=0 := by
  have hc : cAdd x y=0 := derivedValue_injective h.commutator_eq
  have ht₁ : tAdd x x y=0 := by change cAdd x ⁅x,y⁆=0; rw [h.commutator_eq,cAdd_one₂]
  have ht₂ : tAdd y x y=0 := by change cAdd y ⁅x,y⁆=0; rw [h.commutator_eq,cAdd_one₂]
  simp only [addCorrection,hc,ht₁,ht₂,smul_zero,add_zero]

theorem reverseAdd_of_commute (a b : LazardField.{u} q) {x y : G} (h : Commute x y) :
    reverseAdd a b x y=x*y := by rw [reverseAdd,correction_of_commute a b h,derivedValue_zero,mul_one]

theorem derived_mul_move_right (x : G) (d : LazardDerivedAdd G) :
    derivedValue d*x=x*derivedValue (d - commOnDerived (q:=q) x d) := by
  have he : derivedValue d*x=⁅derivedValue d,x⁆*(x*derivedValue d) := by
    rw [commutatorElement_def]
    group
  rw [he,Commute.eq (derived_element_comm_central (Fact.out : GroupClassThreeWords G)
    (derivedValue_mem d) x (x*derivedValue d))]
  have hd : cAdd (derivedValue d) x= -commOnDerived (q:=q) x d :=
    cAdd_skew x (derivedValue d)
  rw [sub_eq_add_neg,derivedValue_add,←hd,cAdd_value,mul_assoc]

theorem mul_swap_derivedCorrection (x y : G) :
    x*y=(y*x)*derivedValue (cAdd x y-tAdd x x y-tAdd y x y) := by
  let D := ⁅x,y⁆
  have hD : D∈commutator G := lower_generator_comm_mem x y
  have hC : cAdd (y*x) D=tAdd y x y+tAdd x x y := by
    rw [cAdd_mul₁,tAdd_right_derived _ _ hD,add_zero]
  have hdc : cAdd D (y*x)= -(tAdd y x y+tAdd x x y) := by
    rw [cAdd_skew (y*x) D,hC]
  calc
    x*y=⁅x,y⁆*(y*x) := by rw [commutatorElement_def]; group
    _=⁅D,y*x⁆*((y*x)*D) := by change D*(y*x)=_; rw [commutatorElement_def D (y*x)]; group
    _=((y*x)*D)*⁅D,y*x⁆ :=
      (derived_element_comm_central (Fact.out : GroupClassThreeWords G) hD (y*x) (y*x*D)).eq
    _=(y*x)*derivedValue (cAdd x y+cAdd D (y*x)) := by
      rw [derivedValue_add,cAdd_value,cAdd_value,mul_assoc]
    _=_ := by rw [hdc]; congr 2; abel

theorem reverseAdd_comm (a b : LazardField.{u} q) (ha : 2*a=1) (x y : G) :
    reverseAdd a b x y=reverseAdd a b y x := by
  have ha₁ : 1-a=a := sub_eq_iff_eq_add.mpr (by rw [←two_mul,ha])
  have hab : (2*a*a-b)+(2*a*a+b)=1 := by
    calc
      _ = (2*a)*(2*a) := by ring
      _ = 1 := by rw [ha,one_mul]
  have h₁ : (2*a*a-b)-1= -(2*a*a+b) := by rw [←hab]; ring
  have h₂ : (2*a*a+b)-1= -(2*a*a-b) := by rw [←hab]; ring
  unfold reverseAdd
  rw [mul_swap_derivedCorrection x y,mul_assoc,←derivedValue_add]
  congr 2
  rw [addCorrection,addCorrection,cAdd_skew x y,tAdd_skew_last y x y,tAdd_skew_last x x y]
  calc
    _ = (1-a) • cAdd x y+((2*a*a-b)-1) • tAdd x x y+((2*a*a+b)-1) • tAdd y x y := by
      simp only [sub_smul,one_smul,neg_smul]
      abel
    _ = (-a) • (-cAdd x y)+(2*a*a-b) • (-tAdd y x y)+(2*a*a+b) • (-tAdd x x y) := by
      rw [ha₁,h₁,h₂]
      simp only [neg_smul,smul_neg,neg_neg]
      abel

end
end InvariantsUniversality.ActiveMiddle.LazardReverse

#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.reverseAdd_comm

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle.LazardReverse
open scoped commutatorElement
universe u
noncomputable section

variable {G : Type u} [Group G] [Fact (GroupClassThreeWords G)]
variable {q : ℕ} [Fact q.Prime] [Fact (GroupExponentDivides G q)]

theorem cAdd_mulLeftDerived (x y : G) (d : LazardDerivedAdd G) :
    cAdd (x*derivedValue d) y=cAdd x y-commOnDerived (q:=q) y d := by
  rw [cAdd_mul₁,tAdd_middle_derived _ (derivedValue_mem d),add_zero]
  change cAdd x y+cAdd (derivedValue d) y=cAdd x y-cAdd y (derivedValue d)
  rw [sub_eq_add_neg,cAdd_skew y (derivedValue d)]

theorem cAdd_mulRightDerived (x y : G) (d : LazardDerivedAdd G) :
    cAdd x (y*derivedValue d)=cAdd x y+commOnDerived (q:=q) x d := by
  rw [cAdd_mul₂,tAdd_right_derived _ _ (derivedValue_mem d),add_zero]
  rfl

theorem cAdd_reverseAdd₁ (a b : LazardField.{u} q) (x y z : G) :
    cAdd (reverseAdd a b x y) z =
      cAdd x z+cAdd y z+tAdd x y z+a • tAdd z x y := by
  rw [reverseAdd,cAdd_mulLeftDerived (q:=q),cAdd_mul₁,commOnDerived_addCorrection,sub_eq_add_neg,neg_smul,neg_neg]

theorem cAdd_reverseAdd₂ (a b : LazardField.{u} q) (x y z : G) :
    cAdd x (reverseAdd a b y z) =
      cAdd x y+cAdd x z+tAdd y x z+(-a) • tAdd x y z := by
  rw [reverseAdd,cAdd_mulRightDerived (q:=q),cAdd_mul₂,commOnDerived_addCorrection]

theorem tAdd_reverseAdd₁ (a b : LazardField.{u} q) (x y z w : G) :
    tAdd (reverseAdd a b x y) z w=tAdd x z w+tAdd y z w := by
  rw [reverseAdd,tAdd_mul₁,tAdd_left_derived (derivedValue_mem _) z w,add_zero,tAdd_mul₁]

theorem tAdd_reverseAdd₂ (a b : LazardField.{u} q) (x y z w : G) :
    tAdd x (reverseAdd a b y z) w=tAdd x y w+tAdd x z w := by
  rw [reverseAdd,tAdd_mul₂,tAdd_middle_derived x (derivedValue_mem _) w,add_zero,tAdd_mul₂]

theorem tAdd_reverseAdd₃ (a b : LazardField.{u} q) (x y z w : G) :
    tAdd x y (reverseAdd a b z w)=tAdd x y z+tAdd x y w := by
  rw [reverseAdd,tAdd_mul₃,tAdd_right_derived x y (derivedValue_mem _),add_zero,tAdd_mul₃]

theorem reverse_add_correction_assoc (a b : LazardField.{u} q) (ha : 2*a=1) (hS : a*a=3*b) (x y z : G) :
    addCorrection a b x y - commOnDerived (q:=q) z (addCorrection a b x y) +
      addCorrection a b (reverseAdd a b x y) z =
        addCorrection a b y z+addCorrection a b x (reverseAdd a b y z) := by
  let r := 2*a*a-b
  let s := 2*a*a+b
  let X := tAdd x y z
  let Y := tAdd y x z
  let Z := tAdd z x y
  let common :=
    (-a) • cAdd x y+(-a) • cAdd x z+(-a) • cAdd y z+
    r • tAdd x x y+s • tAdd y x y+r • tAdd x x z+s • tAdd z x z+r • tAdd y y z+s • tAdd z y z
  have hL : addCorrection a b x y-commOnDerived (q:=q) z (addCorrection a b x y)+
      addCorrection a b (reverseAdd a b x y) z =
        common+(r-a) • X+r • Y+(a-a*a) • Z := by
    rw [commOnDerived_addCorrection]
    unfold addCorrection
    rw [cAdd_reverseAdd₁,tAdd_reverseAdd₁,tAdd_reverseAdd₂,tAdd_reverseAdd₂,tAdd_reverseAdd₂]
    simp only [common,r,s,X,Y,Z,smul_add,add_smul,sub_smul,neg_smul,sub_neg_eq_add]
    simp only [smul_smul]
    abel
  have hR : addCorrection a b y z+addCorrection a b x (reverseAdd a b y z) =
      common+(a*a) • X+(s-a) • Y+s • Z := by
    unfold addCorrection
    rw [cAdd_reverseAdd₂,tAdd_reverseAdd₃,tAdd_reverseAdd₁,tAdd_reverseAdd₃,tAdd_reverseAdd₃]
    simp only [common,r,s,X,Y,Z,smul_add,add_smul,sub_smul,neg_smul]
    simp only [smul_neg,neg_neg,smul_smul]
    abel
  have hj : Y=X+Z := tAdd_jacobi_rearranged _ _ _
  have hX : (r-a)+r=a*a+(s-a) := by
    dsimp [r,s]
    linear_combination hS
  have hZ : r+(a-a*a)=(s-a)+s := by
    dsimp [r,s]
    linear_combination hS-(2*a)*ha
  rw [hL,hR,hj]
  calc
    _ = common+((r-a)+r) • X+(r+(a-a*a)) • Z := by simp only [smul_add,add_smul]; abel
    _ = common+(a*a+(s-a)) • X+((s-a)+s) • Z := by rw [hX,hZ]
    _ = _ := by simp only [smul_add,add_smul]; abel

theorem reverseAdd_assoc (a b : LazardField.{u} q) (ha : 2*a=1) (hS : a*a=3*b) (x y z : G) :
    reverseAdd a b (reverseAdd a b x y) z=reverseAdd a b x (reverseAdd a b y z) := by
  calc
    _ = x*y*z*derivedValue (addCorrection a b x y-commOnDerived (q:=q) z (addCorrection a b x y)+
        addCorrection a b (reverseAdd a b x y) z) := by
      change (x*y*derivedValue (addCorrection a b x y))*z*derivedValue (addCorrection a b (reverseAdd a b x y) z)=_
      rw [mul_assoc (x*y),derived_mul_move_right (q:=q),derivedValue_add]
      simp only [mul_assoc]
    _ = x*y*z*derivedValue (addCorrection a b y z+addCorrection a b x (reverseAdd a b y z)) := by
      rw [reverse_add_correction_assoc a b ha hS]
    _ = _ := by
      change _ = x*(y*z*derivedValue (addCorrection a b y z))*derivedValue (addCorrection a b x (reverseAdd a b y z))
      simp only [derivedValue_add,mul_assoc]

end
end InvariantsUniversality.ActiveMiddle.LazardReverse

#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.reverseAdd_assoc

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle.LazardReverse
open scoped commutatorElement
open Module
universe u
noncomputable section

variable {G : Type u} [Group G] [Fact (GroupClassThreeWords G)]
variable {q : ℕ} [Fact q.Prime] [Fact (GroupExponentDivides G q)]

def reverseBracketValue (a : LazardField.{u} q) (x y : G) : LazardDerivedAdd G :=
  cAdd x y-a • tAdd x x y-a • tAdd y x y

theorem reverseBracketValue_skew (a : LazardField.{u} q) (x y : G) :
    reverseBracketValue a y x= -reverseBracketValue a x y := by
  rw [reverseBracketValue,reverseBracketValue,cAdd_skew x y,tAdd_skew_last y x y,tAdd_skew_last x x y]
  simp only [sub_eq_add_neg,smul_neg,neg_neg]
  abel

theorem reverseBracketValue_self (a : LazardField.{u} q) (x : G) : reverseBracketValue a x x=0 := by
  simp only [reverseBracketValue,cAdd_self,tAdd_last_same,smul_zero,sub_zero]

theorem reverseBracket_add₁ (a b : LazardField.{u} q) (ha : 2*a=1) (x y z : G) :
    reverseBracketValue a (reverseAdd a b x y) z=reverseBracketValue a x z+reverseBracketValue a y z := by
  have hJ := tAdd_jacobi_rearranged x y z
  let U := tAdd x y z
  let V := tAdd y x z
  let W := tAdd z x y
  have hV : V=U+W := hJ
  have e : a+a=1 := by rw [←two_mul,ha]
  have hU : U=a • U+a • U := by rw [←add_smul,e,one_smul]
  rw [reverseBracketValue,cAdd_reverseAdd₁,tAdd_reverseAdd₁,tAdd_reverseAdd₂,tAdd_reverseAdd₂,tAdd_reverseAdd₂,
    reverseBracketValue,reverseBracketValue]
  simp only [smul_add]
  change cAdd x z+cAdd y z+U+a • W-
    (a • tAdd x x z+a • U+(a • V+a • tAdd y y z))-
      (a • tAdd z x z+a • tAdd z y z)
    = cAdd x z-a • tAdd x x z-a • tAdd z x z+(cAdd y z-a • tAdd y y z-a • tAdd z y z)
  rw [hV,smul_add]
  calc
    _ = (cAdd x z-a • tAdd x x z-a • tAdd z x z+(cAdd y z-a • tAdd y y z-a • tAdd z y z))+
          (U-(a • U+a • U)) := by abel
    _ = _ := by rw [←hU,sub_self,add_zero]

theorem reverseBracket_add₂ (a b : LazardField.{u} q) (ha : 2*a=1) (x y z : G) :
    reverseBracketValue a x (reverseAdd a b y z)=reverseBracketValue a x y+reverseBracketValue a x z := by
  rw [reverseBracketValue_skew a (reverseAdd a b y z) x,reverseBracket_add₁ a b ha,neg_add,
    ←reverseBracketValue_skew a y x,←reverseBracketValue_skew a z x]

theorem reverseBracket_right_derived (a : LazardField.{u} q) (x : G) (d : LazardDerivedAdd G) :
    reverseBracketValue a x (derivedValue d) = commOnDerived (q:=q) x d := by
  rw [reverseBracketValue,tAdd_right_derived _ _ (derivedValue_mem d),tAdd_left_derived (derivedValue_mem d),
    smul_zero]
  simp only [sub_zero,commOnDerived_read]

theorem commOnDerived_bracket (a : LazardField.{u} q) (x y z : G) :
    commOnDerived (q:=q) x (reverseBracketValue a y z)=tAdd x y z := by
  rw [reverseBracketValue,map_sub,map_sub,map_smul,map_smul,commOnDerived_tAdd,commOnDerived_tAdd,
    smul_zero,commOnDerived_cAdd]
  simp only [sub_zero]

theorem reverseBracket_cubic_read (a : LazardField.{u} q) (x y z : G) :
    reverseBracketValue a x (derivedValue (reverseBracketValue a y z))=tAdd x y z := by
  rw [reverseBracket_right_derived,commOnDerived_bracket]

theorem reverseBracket_cubic_left_read (a : LazardField.{u} q) (x y z : G) :
    reverseBracketValue a (derivedValue (reverseBracketValue a x y)) z = -tAdd z x y := by
  rw [reverseBracketValue_skew a z _,reverseBracket_cubic_read]

theorem reverseBracket_cubic_annihilates (a : LazardField.{u} q) (x y z w : G) :
    reverseBracketValue a w (derivedValue (tAdd x y z))=0 := by
  rw [reverseBracket_right_derived,commOnDerived_tAdd]

@[ext] structure ReverseLazardCarrier (G : Type u) (q : ℕ) where
  val : G

variable [Fact (3<q)]

def reverseHalf : LazardField.{u} q := (2:LazardField.{u} q)⁻¹
def reverseTwelfth : LazardField.{u} q := (12:LazardField.{u} q)⁻¹

theorem reverseHalf_twice : 2*reverseHalf (q:=q)=1 :=
  bch_half_twice (lazardField_two_ne_zero (Fact.out : 3<q))

theorem reverseHalf_square : reverseHalf (q:=q)*reverseHalf (q:=q)=3*reverseTwelfth (q:=q) :=
  bch_half_square (lazardField_two_ne_zero (Fact.out : 3<q)) (lazardField_three_ne_zero (Fact.out : 3<q))

namespace ReverseLazardCarrier

instance : Zero (ReverseLazardCarrier G q) := ⟨⟨1⟩⟩
instance : Add (ReverseLazardCarrier G q) := ⟨fun x y=>⟨reverseAdd (reverseHalf (q:=q)) reverseTwelfth x.val y.val⟩⟩
instance : Neg (ReverseLazardCarrier G q) := ⟨fun x=>⟨x.val⁻¹⟩⟩

instance : AddCommGroup (ReverseLazardCarrier G q) where
  zero := 0
  add := (·+·)
  neg := Neg.neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := ReverseLazardCarrier.ext (reverseAdd_assoc reverseHalf reverseTwelfth reverseHalf_twice
    reverseHalf_square x.val y.val z.val)
  zero_add x := ReverseLazardCarrier.ext ((reverseAdd_of_commute reverseHalf reverseTwelfth (Commute.one_left x.val)).trans (one_mul _))
  add_zero x := ReverseLazardCarrier.ext ((reverseAdd_of_commute reverseHalf reverseTwelfth (Commute.one_right x.val)).trans (mul_one _))
  neg_add_cancel x := ReverseLazardCarrier.ext ((reverseAdd_of_commute reverseHalf reverseTwelfth (Commute.inv_left_self x.val)).trans
    (inv_mul_cancel _))
  add_comm x y := ReverseLazardCarrier.ext (reverseAdd_comm reverseHalf reverseTwelfth reverseHalf_twice x.val y.val)

def carrierEquiv : ReverseLazardCarrier G q ≃ G where
  toFun := ReverseLazardCarrier.val
  invFun := ReverseLazardCarrier.mk
  left_inv := fun _=>rfl
  right_inv := fun _=>rfl

omit [Fact (GroupClassThreeWords G)] [Fact q.Prime] [Fact (GroupExponentDivides G q)] [Fact (3<q)] in
theorem val_zero : (0:ReverseLazardCarrier G q).val=1 := rfl
omit [Fact (3<q)] in
theorem val_add (x y : ReverseLazardCarrier G q) :
    (x+y).val=reverseAdd (q:=q) reverseHalf reverseTwelfth x.val y.val := rfl
omit [Fact (GroupClassThreeWords G)] [Fact q.Prime] [Fact (GroupExponentDivides G q)] [Fact (3<q)] in
theorem val_neg (x : ReverseLazardCarrier G q) : (-x).val=x.val⁻¹ := rfl

theorem val_nsmul (x : ReverseLazardCarrier G q) (n : ℕ) : (n • x).val=x.val^n := by
  induction n with
  | zero => rw [zero_nsmul,pow_zero,val_zero]
  | succ n hn =>
    rw [succ_nsmul,val_add,hn,reverseAdd_of_commute _ _ ((Commute.refl x.val).pow_left n),pow_succ]

instance : Module (LazardField.{u} q) (ReverseLazardCarrier G q) :=
  lazardFieldModuleOfExponent (q:=q)
    (fun x=>ReverseLazardCarrier.ext ((val_nsmul x q).trans ((Fact.out : GroupExponentDivides G q) x.val)))

theorem val_smul (c : LazardField.{u} q) (x : ReverseLazardCarrier G q) :
    (c • x).val=x.val^c.down.val := val_nsmul x _

def bracket (x y : ReverseLazardCarrier G q) : ReverseLazardCarrier G q :=
  ⟨derivedValue (reverseBracketValue (reverseHalf (q:=q)) x.val y.val)⟩

theorem bracket_add₁ (x y z : ReverseLazardCarrier G q) : bracket (x+y) z=bracket x z+bracket y z := by
  apply ReverseLazardCarrier.ext
  change derivedValue (reverseBracketValue reverseHalf (reverseAdd reverseHalf reverseTwelfth x.val y.val) z.val)=_
  rw [reverseBracket_add₁ reverseHalf reverseTwelfth reverseHalf_twice,derivedValue_add,val_add]
  exact (reverseAdd_of_commute reverseHalf reverseTwelfth (derived_elements_commute
    (Fact.out : GroupClassThreeWords G) (derivedValue_mem _) (derivedValue_mem _))).symm

theorem bracket_add₂ (x y z : ReverseLazardCarrier G q) : bracket x (y+z)=bracket x y+bracket x z := by
  apply ReverseLazardCarrier.ext
  change derivedValue (reverseBracketValue reverseHalf x.val (reverseAdd reverseHalf reverseTwelfth y.val z.val))=_
  rw [reverseBracket_add₂ reverseHalf reverseTwelfth reverseHalf_twice,derivedValue_add,val_add]
  exact (reverseAdd_of_commute reverseHalf reverseTwelfth (derived_elements_commute
    (Fact.out : GroupClassThreeWords G) (derivedValue_mem _) (derivedValue_mem _))).symm

def bracketAddHomLeft (y : ReverseLazardCarrier G q) :
    ReverseLazardCarrier G q→+ReverseLazardCarrier G q where
  toFun x := bracket x y
  map_add' x z := bracket_add₁ x z y
  map_zero' := by
    apply ReverseLazardCarrier.ext
    change derivedValue (reverseBracketValue (reverseHalf (q:=q)) 1 y.val)=1
    rw [reverseBracketValue,cAdd_one₁,show tAdd 1 1 y.val=0 by unfold tAdd; rw [commutatorElement_one_left,cAdd_one₁],
      show tAdd y.val 1 y.val=0 by unfold tAdd; rw [commutatorElement_one_left,cAdd_one₂],
      smul_zero]
    simp only [sub_zero,derivedValue_zero]

def bracketAddHomRight (x : ReverseLazardCarrier G q) :
    ReverseLazardCarrier G q→+ReverseLazardCarrier G q where
  toFun y := bracket x y
  map_add' y z := bracket_add₂ x y z
  map_zero' := by
    apply ReverseLazardCarrier.ext
    change derivedValue (reverseBracketValue (reverseHalf (q:=q)) x.val 1)=1
    rw [reverseBracketValue,cAdd_one₂,show tAdd x.val x.val 1=0 by unfold tAdd; rw [commutatorElement_one_right,cAdd_one₂],
      show tAdd 1 x.val 1=0 by unfold tAdd; rw [commutatorElement_one_right,cAdd_one₂],
      smul_zero]
    simp only [sub_zero,derivedValue_zero]

def bracketMap : ReverseLazardCarrier G q→ₗ[LazardField.{u} q]ReverseLazardCarrier G q→ₗ[LazardField.{u} q]ReverseLazardCarrier G q where
  toFun x :=
    { toAddHom := bracketAddHomRight x
      map_smul' c y := by
        change bracketAddHomRight x (c.down.val • y)=c.down.val • bracketAddHomRight x y
        exact map_nsmul _ _ _ }
  map_add' x z := LinearMap.ext (fun y=>bracket_add₁ x z y)
  map_smul' c x := LinearMap.ext (fun y=>by
    change bracketAddHomLeft y (c.down.val • x)=c.down.val • bracketAddHomLeft y x
    exact map_nsmul _ _ _)

theorem bracketMap_lie : LieLaw (bracketMap (G:=G) (q:=q)) := by
  refine ⟨?_,?_⟩
  · intro x
    apply ReverseLazardCarrier.ext
    change derivedValue (reverseBracketValue (reverseHalf (q:=q)) x.val x.val)=1
    rw [reverseBracketValue_self,derivedValue_zero]
  · intro x y z
    apply ReverseLazardCarrier.ext
    change derivedValue (reverseBracketValue (reverseHalf (q:=q)) x.val
        (derivedValue (reverseBracketValue (reverseHalf (q:=q)) y.val z.val)))=
      reverseAdd (reverseHalf (q:=q)) reverseTwelfth
        (derivedValue (reverseBracketValue (reverseHalf (q:=q))
          (derivedValue (reverseBracketValue (reverseHalf (q:=q)) x.val y.val)) z.val))
        (derivedValue (reverseBracketValue (reverseHalf (q:=q)) y.val
          (derivedValue (reverseBracketValue (reverseHalf (q:=q)) x.val z.val))))
    rw [reverseBracket_cubic_read,reverseBracket_cubic_left_read,reverseBracket_cubic_read,
      reverseAdd_of_commute _ _ (derived_elements_commute (Fact.out : GroupClassThreeWords G)
        (derivedValue_mem _) (derivedValue_mem _)),←derivedValue_add]
    congr 1
    have hh := tAdd_jacobi_rearranged x.val y.val z.val
    rw [hh]
    abel

theorem bracketMap_fourth : FourthZero (bracketMap (G:=G) (q:=q)) := by
  intro w x y z
  apply ReverseLazardCarrier.ext
  change derivedValue (reverseBracketValue (reverseHalf (q:=q))
      (derivedValue (reverseBracketValue (reverseHalf (q:=q))
        (derivedValue (reverseBracketValue (reverseHalf (q:=q)) w.val x.val)) y.val)) z.val)=1
  rw [reverseBracket_cubic_left_read,tAdd_middle_derived _ (derivedValue_mem _) _,neg_zero,derivedValue_zero]

end ReverseLazardCarrier

end
end InvariantsUniversality.ActiveMiddle.LazardReverse

#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.ReverseLazardCarrier.bracketMap_lie
#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.ReverseLazardCarrier.bracketMap_fourth

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle.LazardReverse
open scoped commutatorElement
open Module
universe u
noncomputable section

variable {G H : Type u} [Group G] [Group H]
variable [Fact (GroupClassThreeWords G)] [Fact (GroupClassThreeWords H)]
variable {q : ℕ} [Fact q.Prime]
variable [Fact (GroupExponentDivides G q)] [Fact (GroupExponentDivides H q)]

theorem reverseBracketValue_word (a : LazardField.{u} q) (x y : G) :
    derivedValue (reverseBracketValue a x y)=lazardWordBracket a x y := by
  simp only [reverseBracketValue,sub_eq_add_neg,←neg_smul,derivedValue_add,derivedValue_smul,
    cAdd_value,lazardWordBracket]
  rfl

theorem addCorrection_word_value (a b : LazardField.{u} q) (x y : G) :
    addCorrection a b x y =
      (-a) • reverseBracketValue a x y+(a*a-b) • tAdd x x y+(a*a+b) • tAdd y x y := by
  have h : 2*a*a=a*a+a*a := by ring
  simp only [addCorrection,reverseBracketValue,h,smul_sub,smul_smul,neg_mul,sub_smul,add_smul,neg_smul]
  abel

theorem reverseAdd_word (a b : LazardField.{u} q) (x y : G) :
    reverseAdd a b x y=lazardWordAdd a b x y := by
  simp only [reverseAdd,addCorrection_word_value,derivedValue_add,derivedValue_smul,
    reverseBracketValue_word,tAdd_value,lazardWordAdd,mul_assoc]
  rfl

theorem reverseAdd_derived (a b : LazardField.{u} q) (x : G) (d : LazardDerivedAdd G) :
    reverseAdd a b x (derivedValue d)=x * derivedValue (d-a • commOnDerived (q:=q) x d) := by
  rw [reverseAdd,addCorrection,tAdd_right_derived _ _ (derivedValue_mem d),tAdd_right_derived _ _ (derivedValue_mem d),
    smul_zero,smul_zero,add_zero,add_zero,mul_assoc,sub_eq_add_neg,derivedValue_add,←neg_smul,commOnDerived_read]

theorem commOnDerived_reverseAdd (a b : LazardField.{u} q) (x y : G) (d : LazardDerivedAdd G) :
    commOnDerived (q:=q) (reverseAdd a b x y) d=commOnDerived (q:=q) x d+commOnDerived (q:=q) y d := by
  rw [reverseAdd,commOnDerived_mul,commOnDerived_derived _ (derivedValue_mem _) _,add_zero,commOnDerived_mul]

variable [Fact (3<q)]

namespace ReverseLazardCarrier

def map (f : G→*H) : ReverseLazardCarrier G q→ₗ[LazardField.{u} q]ReverseLazardCarrier H q where
  toFun x := ⟨f x.val⟩
  map_add' x y := ReverseLazardCarrier.ext (by
    change f (x+y).val = ((⟨f x.val⟩ : ReverseLazardCarrier H q)+⟨f y.val⟩).val
    rw [val_add,val_add,reverseAdd_word,reverseAdd_word,lazardWordAdd_map])
  map_smul' c x := ReverseLazardCarrier.ext (by
    change f (c • x).val=(c • (⟨f x.val⟩ : ReverseLazardCarrier H q)).val
    rw [val_smul,val_smul,map_pow])

theorem val_map (f : G→*H) (x : ReverseLazardCarrier G q) :
    (map f x).val=f x.val := rfl

theorem map_injective (f : G→*H) (hf : Function.Injective f) :
    Function.Injective (map (q:=q) f) := fun _ _ e=>ReverseLazardCarrier.ext (hf (congrArg ReverseLazardCarrier.val e))

theorem map_bracket (f : G→*H) (x y : ReverseLazardCarrier G q) :
    map f (bracketMap x y)=bracketMap (map f x) (map f y) := by
  apply ReverseLazardCarrier.ext
  change f (derivedValue (reverseBracketValue (reverseHalf (q:=q)) x.val y.val)) =
    derivedValue (reverseBracketValue (reverseHalf (q:=q)) (f x.val) (f y.val))
  rw [reverseBracketValue_word,reverseBracketValue_word,lazardWordBracket_map]

end ReverseLazardCarrier

omit [Fact (3<q)] in
theorem reverse_bch_product_value (a b : LazardField.{u} q) (x y : G) :
    reverseAdd a b (reverseAdd a b (reverseAdd a b x y)
      (derivedValue (a • reverseBracketValue a x y)))
      (derivedValue (b • (tAdd x x y-tAdd y x y)))=x*y := by
  let X := tAdd x x y
  let Y := tAdd y x y
  let L := reverseBracketValue a x y
  let Z := b • (X-Y)
  have hz (v : G) : commOnDerived (q:=q) v Z=0 := by
    simp only [Z,X,Y,map_smul,map_sub,commOnDerived_tAdd,sub_zero,smul_zero]
  have hL : commOnDerived (q:=q) (reverseAdd a b x y) (a • L)=a • (X+Y) := by
    rw [commOnDerived_reverseAdd,map_smul,map_smul,commOnDerived_bracket,commOnDerived_bracket,smul_add]
  have h0 : addCorrection a b x y+(a • L-a • (a • (X+Y)))+Z=0 := by
    have h : 2*a*a=a*a+a*a := by ring
    simp only [addCorrection,L,reverseBracketValue,X,Y,Z,h,neg_smul,sub_smul,add_smul,
      smul_smul,smul_sub,smul_add]
    abel
  change reverseAdd a b (reverseAdd a b (reverseAdd a b x y) (derivedValue (a • L))) (derivedValue Z)=_
  rw [reverseAdd_derived _ _ _ Z,hz,smul_zero,sub_zero]
  rw [reverseAdd_derived _ _ _ (a • L),hL,reverseAdd]
  rw [mul_assoc,mul_assoc,←derivedValue_add,←derivedValue_add]
  have h' : addCorrection a b x y+(a • L-a • (a • (X+Y))+Z)=0 := by simpa only [←add_assoc] using h0
  rw [h',derivedValue_zero,mul_one]

namespace ReverseLazardCarrier

theorem reverseBCH_val (x y : ReverseLazardCarrier G q) :
    (classThreeBCH (bracketMap (G:=G) (q:=q)) reverseHalf reverseTwelfth x y).val = x.val*y.val := by
  let a := reverseHalf (q:=q)
  let b := reverseTwelfth (q:=q)
  let L := reverseBracketValue a x.val y.val
  let X := tAdd x.val x.val y.val
  let Y := tAdd y.val x.val y.val
  have hS : (bchSymmetricThird (bracketMap (G:=G) (q:=q)) x y).val=derivedValue (X-Y) := by
    change reverseAdd a b (derivedValue (reverseBracketValue a x.val
        (derivedValue (reverseBracketValue a x.val y.val))))
      (derivedValue (reverseBracketValue a y.val
        (derivedValue (reverseBracketValue a y.val x.val))))=_
    rw [reverseBracket_cubic_read,reverseBracket_cubic_read,tAdd_skew_last y.val x.val y.val,
      reverseAdd_of_commute _ _ (derived_elements_commute (Fact.out : GroupClassThreeWords G)
        (derivedValue_mem _) (derivedValue_mem _)),sub_eq_add_neg,derivedValue_add]
  rw [classThreeBCH,val_add,val_add,val_add,val_smul,val_smul,hS]
  have hB : (bracketMap x y).val=derivedValue L := rfl
  rw [hB,←derivedValue_smul,←derivedValue_smul]
  exact reverse_bch_product_value a b x.val y.val

def recoveredGroup : G≃*
    PrimeLazardGroup (Fact.out : 3<q) (bracketMap (G:=G) (q:=q)) bracketMap_lie bracketMap_fourth where
  toFun x := ⟨⟨x⟩⟩
  invFun x := x.val.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := BCHGroup.ext (ReverseLazardCarrier.ext (reverseBCH_val ⟨x⟩ ⟨y⟩).symm)

end ReverseLazardCarrier

end
end InvariantsUniversality.ActiveMiddle.LazardReverse

#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.ReverseLazardCarrier.map_bracket
#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.ReverseLazardCarrier.recoveredGroup

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped commutatorElement
universe u
noncomputable section

variable {q : ℕ} [Fact q.Prime]

def groupThirdSubgroup (G : Type u) [Group G] : Subgroup G :=
  ⁅commutator G,(⊤ : Subgroup G)⁆

theorem classThreeWords_iff_fourth_subgroup_trivial (G : Type u) [Group G] :
    GroupClassThreeWords G ↔ ⁅groupThirdSubgroup G,(⊤ : Subgroup G)⁆=⊥ := by
  constructor
  · intro h
    apply le_antisymm _ bot_le
    rw [Subgroup.commutator_le]
    intro d hd x _
    exact (LazardReverse.derived_comm_central_three h hd x).commutator_eq
  · intro h w x y z
    have e₁ : ⁅w,x⁆∈commutator G := LazardReverse.lower_generator_comm_mem w x
    have e₂ : ⁅⁅w,x⁆,y⁆∈groupThirdSubgroup G :=
      Subgroup.commutator_mem_commutator e₁ (Subgroup.mem_top y)
    have e₃ : ⁅⁅⁅w,x⁆,y⁆,z⁆∈⁅groupThirdSubgroup G,(⊤ : Subgroup G)⁆ :=
      Subgroup.commutator_mem_commutator e₂ (Subgroup.mem_top z)
    rw [h] at e₃
    exact e₃

namespace BCHGroup

variable {A : Type u} [AddCommGroup A] [Module (LazardField.{u} q) A]
variable {p : A→ₗ[LazardField.{u} q]A→ₗ[LazardField.{u} q]A} {h : LieLaw p} {h4 : FourthZero p}
variable {a b : LazardField.{u} q} {ha : a*a=3*b}
local notation "BCH" => BCHGroup p h h4 a b ha

theorem val_mul_inside_square (x y : BCH) (hx : x.val∈square p) (hy : y.val∈square p) :
    (x*y).val=x.val+y.val := by
  simp only [val_mul,classThreeBCH,bchSymmetricThird,square_square_zero (Or.inr h) h4 hx hy,
    square_square_zero (Or.inr h) h4 hy hx,map_zero,smul_zero,add_zero]

def subspaceGroup (U : Submodule (LazardField.{u} q) A) (hU : U≤square p) :
    Subgroup BCH where
  carrier := {x | x.val∈U}
  one_mem' := by change (1:BCH).val ∈ U; rw [val_one]; exact U.zero_mem
  mul_mem' := by
    intro x y hx hy
    change x.val∈U at hx; change y.val∈U at hy
    change (x*y).val∈U
    rw [val_mul_inside_square x y (hU hx) (hU hy)]
    exact U.add_mem hx hy
  inv_mem' := by
    intro x hx
    change x.val∈U at hx; change x⁻¹.val∈U
    rw [val_inv]
    exact U.neg_mem hx

theorem val_mem_square_of_derived (hc : 2*a=1) (x : BCH) (hx : x∈commutator BCH) :
    x.val∈square p := by
  have hle : commutator BCH ≤ subspaceGroup (h:=h) (h4:=h4) (a:=a) (b:=b) (ha:=ha) (square p) le_rfl := by
    rw [_root_.commutator_def,Subgroup.commutator_le]
    intro x _ y _
    exact commutator_in_square hc x y
  exact hle hx

def subspaceOfSubgroup (H : Subgroup BCH) (hH : ∀ x∈H,x.val∈square p) :
    Submodule (LazardField.{u} q) A where
  carrier := {x | (BCHGroup.mk x : BCH)∈H}
  zero_mem' := by change (1:BCH)∈H; exact H.one_mem
  add_mem' := by
    intro x y hx hy
    change (BCHGroup.mk x : BCH)∈H at hx
    change (BCHGroup.mk y : BCH)∈H at hy
    have e : (BCHGroup.mk (x+y) : BCH)=(BCHGroup.mk x)*(BCHGroup.mk y) :=
      BCHGroup.ext (val_mul_inside_square _ _ (hH _ hx) (hH _ hy)).symm
    change (BCHGroup.mk (x+y) : BCH)∈H
    rw [e]
    exact H.mul_mem hx hy
  smul_mem' := by
    intro c x hx
    change (BCHGroup.mk x : BCH)∈H at hx
    change (BCHGroup.mk (c • x) : BCH)∈H
    rw [show (BCHGroup.mk (c • x) : BCH)=(BCHGroup.mk x)^c.down.val from
      BCHGroup.ext (val_primeScalarPower (BCHGroup.mk x) c).symm]
    exact H.pow_mem hx _

theorem wordBracket_mem_derived (x y : BCH) : lazardWordBracket a x y∈commutator BCH := by
  unfold lazardWordBracket
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (LazardReverse.lower_generator_comm_mem _ _)
    (Subgroup.pow_mem _ (LazardReverse.lower_generator_comm_mem _ _) _))
    (Subgroup.pow_mem _ (LazardReverse.lower_generator_comm_mem _ _) _)

theorem val_mem_square_iff_derived (hc : 2*a=1) (x : BCH) :
    x.val∈square p ↔ x∈commutator BCH := by
  refine ⟨?_,val_mem_square_of_derived hc x⟩
  have hle : square p ≤ subspaceOfSubgroup (commutator BCH) (val_mem_square_of_derived hc) := by
    rw [square,Submodule.span_le]
    rintro v ⟨⟨x,y⟩,rfl⟩
    change (BCHGroup.mk (p x y) : BCH)∈commutator BCH
    have e : (BCHGroup.mk (p x y) : BCH)=lazardWordBracket a (BCHGroup.mk x : BCH) (BCHGroup.mk y) :=
      BCHGroup.ext (val_lazardWordBracket hc _ _).symm
    rw [e]
    exact wordBracket_mem_derived _ _
  exact fun hx=>hle hx

theorem val_mem_annihilator_iff_center (hc : 2*a=1) (x : BCH) :
    x.val∈annihilator p ↔ x∈Subgroup.center BCH := by
  constructor
  · intro hx
    rw [Subgroup.mem_center_iff]
    intro y
    have he : ⁅x,y⁆=1 := (commutator_iff_original_bracket hc x y).2 (annihilator_test hx y.val).1
    exact (commutatorElement_eq_one_iff_commute.mp he).eq.symm
  · intro hx
    rw [Subgroup.mem_center_iff] at hx
    change ∀ y,p x.val y=0 ∧ p y x.val=0
    intro y
    have hy : Commute x (BCHGroup.mk y : BCH) := (hx (BCHGroup.mk y)).symm
    have hbr : p x.val y=0 := (commutator_iff_original_bracket hc x (BCHGroup.mk y)).mp hy.commutator_eq
    exact ⟨hbr,by rw [h.antisymmetric y x.val,hbr,neg_zero]⟩

theorem thirdPower_le_square : thirdPower p≤square p := by
  rw [thirdPower,Submodule.span_le]
  rintro v (⟨⟨x,y,z⟩,rfl⟩ | ⟨⟨x,y,z⟩,rfl⟩)
  all_goals exact product_mem_square _ _ _

theorem left_square_bracket_in_third {x : A} (hx : x∈square p) (y : A) :
    p x y∈thirdPower p := by
  refine Submodule.span_induction (p:=fun v _=>p v y∈thirdPower p) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨i,j⟩,rfl⟩
    exact Submodule.subset_span (Or.inl ⟨(i,j,y),rfl⟩)
  · simp
  · intro v w _ _ hv hw
    rw [map_add,LinearMap.add_apply]
    exact (thirdPower p).add_mem hv hw
  · intro c v _ hv
    rw [map_smul,LinearMap.smul_apply]
    exact (thirdPower p).smul_mem _ hv

theorem val_mem_third_of_thirdSubgroup (hc : 2*a=1) (x : BCH) (hx : x∈groupThirdSubgroup BCH) :
    x.val∈thirdPower p := by
  have hle : groupThirdSubgroup BCH ≤ subspaceGroup (h:=h) (h4:=h4) (a:=a) (b:=b) (ha:=ha)
      (thirdPower p) thirdPower_le_square := by
    rw [groupThirdSubgroup,Subgroup.commutator_le]
    intro y hy z _
    change (leftGroupComm y z).val ∈ thirdPower p
    rw [val_commutator_of_left_square hc y z (val_mem_square_of_derived hc y hy)]
    exact left_square_bracket_in_third (val_mem_square_of_derived hc y hy) _
  exact hle hx

theorem val_mem_third_iff_thirdSubgroup (hc : 2*a=1) (x : BCH) :
    x.val∈thirdPower p ↔ x∈groupThirdSubgroup BCH := by
  refine ⟨?_,val_mem_third_of_thirdSubgroup hc x⟩
  have hle : thirdPower p ≤ subspaceOfSubgroup (groupThirdSubgroup BCH)
      (fun y hy=>thirdPower_le_square (val_mem_third_of_thirdSubgroup hc y hy)) := by
    rw [thirdPower,Submodule.span_le]
    rintro v (⟨⟨x,y,z⟩,rfl⟩ | ⟨⟨x,y,z⟩,rfl⟩)
    · change (BCHGroup.mk (p (p x y) z) : BCH)∈groupThirdSubgroup BCH
      let w := (BCHGroup.mk (p x y) : BCH)
      have hw : w∈commutator BCH := (val_mem_square_iff_derived hc w).mp (product_mem_square p _ _)
      have he : (BCHGroup.mk (p (p x y) z) : BCH)=leftGroupComm w (BCHGroup.mk z) :=
        BCHGroup.ext (val_commutator_of_left_square hc w _ (product_mem_square p _ _)).symm
      rw [he]
      exact Subgroup.commutator_mem_commutator hw (Subgroup.mem_top _)
    · change (BCHGroup.mk (p x (p y z)) : BCH)∈groupThirdSubgroup BCH
      let w := (BCHGroup.mk (p y z) : BCH)
      have hw : w∈commutator BCH := (val_mem_square_iff_derived hc w).mp (product_mem_square p _ _)
      have he : (BCHGroup.mk (p x (p y z)) : BCH)=(leftGroupComm w (BCHGroup.mk x))⁻¹ := by
        apply BCHGroup.ext
        rw [val_inv,val_commutator_of_left_square hc w _ (product_mem_square p _ _)]
        exact h.antisymmetric x (p y z)
      rw [he]
      exact Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator hw (Subgroup.mem_top _))
  exact fun hx=>hle hx

end BCHGroup
end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.classThreeWords_iff_fourth_subgroup_trivial
#print axioms InvariantsUniversality.ActiveMiddle.BCHGroup.val_mem_square_iff_derived
#print axioms InvariantsUniversality.ActiveMiddle.BCHGroup.val_mem_annihilator_iff_center
#print axioms InvariantsUniversality.ActiveMiddle.BCHGroup.val_mem_third_iff_thirdSubgroup

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle.LazardReverse
open Module
open scoped commutatorElement
universe u
noncomputable section

variable {G H : Type u} [Group G] [Group H]

theorem map_derived_group_equiv (e : G≃*H) :
    (commutator G).map e.toMonoidHom=commutator H := by
  rw [map_commutator_eq,MonoidHom.range_eq_top.mpr e.surjective,←_root_.commutator_def]

theorem groupEquiv_derived_iff (e : G≃*H) (x : G) :
    e x∈commutator H ↔ x∈commutator G := by
  rw [←map_derived_group_equiv e]
  constructor
  · rintro ⟨y,hy,he⟩
    exact (e.injective he) ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem map_groupThird_equiv (e : G≃*H) :
    (groupThirdSubgroup G).map e.toMonoidHom=groupThirdSubgroup H := by
  rw [groupThirdSubgroup,Subgroup.map_commutator,map_derived_group_equiv,
    ←MonoidHom.range_eq_map,MonoidHom.range_eq_top.mpr e.surjective]
  rfl

theorem groupEquiv_third_iff (e : G≃*H) (x : G) :
    e x∈groupThirdSubgroup H ↔ x∈groupThirdSubgroup G := by
  rw [←map_groupThird_equiv e]
  constructor
  · rintro ⟨y,hy,he⟩
    exact (e.injective he) ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem groupEquiv_center_iff (e : G≃*H) (x : G) :
    e x∈Subgroup.center H ↔ x∈Subgroup.center G := by
  simp only [Subgroup.mem_center_iff]
  constructor
  · intro hx y
    exact e.injective (by simpa only [map_mul] using hx (e y))
  · intro hx y
    obtain ⟨y,rfl⟩ := e.surjective y
    simpa only [map_mul] using congrArg e (hx y)

variable [Fact (GroupClassThreeWords G)] [Fact (GroupClassThreeWords H)]
variable {q : ℕ} [Fact q.Prime]
variable [Fact (GroupExponentDivides G q)] [Fact (GroupExponentDivides H q)]

def derivedCentralSubmodule (G : Type u) [Group G] [Fact (GroupClassThreeWords G)]
    (q : ℕ) [Fact q.Prime] [Fact (GroupExponentDivides G q)] :
    Submodule (LazardField.{u} q) (LazardDerivedAdd G) where
  carrier := {x | derivedValue x ∈ Subgroup.center G}
  zero_mem' := by rw [Set.mem_ofPred_eq,derivedValue_zero]; exact (Subgroup.center G).one_mem
  add_mem' := by
    intro x y hx hy
    change derivedValue (x+y)∈Subgroup.center G
    rw [derivedValue_add]
    exact (Subgroup.center G).mul_mem hx hy
  smul_mem' := by
    intro c x hx
    change derivedValue (c • x)∈Subgroup.center G
    rw [derivedValue_smul]
    exact (Subgroup.center G).pow_mem hx _

abbrev GroupMiddleCarrier (G : Type u) [Group G] [Fact (GroupClassThreeWords G)]
    (q : ℕ) [Fact q.Prime] [Fact (GroupExponentDivides G q)] :=
  LazardDerivedAdd G ⧸ derivedCentralSubmodule G q

def derivedLinearEquiv (e : G≃*H) :
    LazardDerivedAdd G ≃ₗ[LazardField.{u} q] LazardDerivedAdd H where
  toFun x := Additive.ofMul ⟨e (derivedValue x),(groupEquiv_derived_iff e _).2 (derivedValue_mem x)⟩
  invFun x := Additive.ofMul ⟨e.symm (derivedValue x),(groupEquiv_derived_iff e.symm _).2 (derivedValue_mem x)⟩
  left_inv x := derivedValue_injective (e.symm_apply_apply _)
  right_inv x := derivedValue_injective (e.apply_symm_apply _)
  map_add' x y := derivedValue_injective (by simp only [derivedValue_add,map_mul]; rfl)
  map_smul' c x := derivedValue_injective (by
    change e (derivedValue (c • x))=derivedValue (c • (Additive.ofMul ⟨e (derivedValue x),_⟩ : LazardDerivedAdd H))
    rw [derivedValue_smul,derivedValue_smul,map_pow]; rfl)

theorem derivedLinearEquiv_val (e : G≃*H) (x : LazardDerivedAdd G) :
    derivedValue (derivedLinearEquiv (q:=q) e x)=e (derivedValue x) := rfl

def groupEquiv_middle (e : G≃*H) :
    GroupMiddleCarrier G q ≃ₗ[LazardField.{u} q] GroupMiddleCarrier H q :=
  Submodule.Quotient.equiv _ _ (derivedLinearEquiv e) (by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (groupEquiv_center_iff e _).2 hx
    · intro hy
      obtain ⟨x,rfl⟩ := (derivedLinearEquiv (q:=q) e).surjective y
      exact ⟨x,(groupEquiv_center_iff e _).1 hy,rfl⟩)

section BchLayer

variable {A : Type u} [AddCommGroup A] [Module (LazardField.{u} q) A]
variable {p : A→ₗ[LazardField.{u} q]A→ₗ[LazardField.{u} q]A} {h : LieLaw p} {h4 : FourthZero p}
variable [Fact (3<q)]
local notation "PG" => PrimeLazardGroup (Fact.out : 3<q) p h h4

scoped instance primeBCH_classThreeFact : Fact (GroupClassThreeWords PG) := ⟨PrimeLazardGroup_classThree (Fact.out : 3<q)⟩
scoped instance primeBCH_exponentFact : Fact (GroupExponentDivides PG q) := ⟨BCHGroup.prime_exponent⟩

theorem primeBCH_halfNormal : 2*(2:LazardField.{u} q)⁻¹=1 :=
  bch_half_twice (lazardField_two_ne_zero (Fact.out : 3<q))

def primeBCH_derivedEquivSquare : LazardDerivedAdd PG ≃ₗ[LazardField.{u} q]square p where
  toFun x := ⟨(derivedValue x).val,BCHGroup.val_mem_square_of_derived primeBCH_halfNormal _ (derivedValue_mem x)⟩
  invFun x := Additive.ofMul ⟨⟨x.val⟩,(BCHGroup.val_mem_square_iff_derived primeBCH_halfNormal _).1 x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' x y := Subtype.ext (by
    change (derivedValue (x+y)).val=(derivedValue x).val+(derivedValue y).val
    rw [derivedValue_add,BCHGroup.val_mul_inside_square _ _
      (BCHGroup.val_mem_square_of_derived primeBCH_halfNormal _ (derivedValue_mem x))
      (BCHGroup.val_mem_square_of_derived primeBCH_halfNormal _ (derivedValue_mem y))])
  map_smul' c x := Subtype.ext (by
    change (derivedValue (c • x)).val=c • (derivedValue x).val
    rw [derivedValue_smul,BCHGroup.val_primeScalarPower])

def primeBCH_middleEquiv :
    GroupMiddleCarrier PG q ≃ₗ[LazardField.{u} q] (square p ⧸ centralSquare p) :=
  Submodule.Quotient.equiv _ _ primeBCH_derivedEquivSquare (by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (BCHGroup.val_mem_annihilator_iff_center primeBCH_halfNormal (derivedValue x)).2 hx
    · intro hy
      obtain ⟨x,rfl⟩ := (primeBCH_derivedEquivSquare (p:=p) (h:=h) (h4:=h4)).surjective y
      exact ⟨x,(BCHGroup.val_mem_annihilator_iff_center primeBCH_halfNormal (derivedValue x)).1 hy,rfl⟩)

def primeBCH_recoveredLieEquiv : ReverseLazardCarrier PG q ≃ₗ[LazardField.{u} q] A where
  toFun x := x.val.val
  invFun x := ⟨⟨x⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' x y := by
    change (ReverseLazardCarrier.val (x+y)).val=x.val.val+y.val.val
    rw [ReverseLazardCarrier.val_add,reverseAdd_word]
    exact BCHGroup.val_lazardWordAdd primeBCH_halfNormal x.val y.val
  map_smul' c x := by
    change (ReverseLazardCarrier.val (c • x)).val=c • x.val.val
    rw [ReverseLazardCarrier.val_smul,BCHGroup.val_primeScalarPower]

theorem primeBCH_recoveredLieEquiv_bracket (x y : ReverseLazardCarrier PG q) :
    primeBCH_recoveredLieEquiv (ReverseLazardCarrier.bracketMap x y) =
    p (primeBCH_recoveredLieEquiv x) (primeBCH_recoveredLieEquiv y) := by
  change (derivedValue (reverseBracketValue (reverseHalf (q:=q)) x.val y.val)).val=p x.val.val y.val.val
  rw [reverseBracketValue_word]
  exact BCHGroup.val_lazardWordBracket primeBCH_halfNormal x.val y.val

end BchLayer

variable [Fact (3<q)]

def groupMiddleEquiv_actualLie :
    GroupMiddleCarrier G q ≃ₗ[LazardField.{u} q]
      (square (K:=LazardField.{u} q) (ReverseLazardCarrier.bracketMap (G:=G) (q:=q)) ⧸ centralSquare (K:=LazardField.{u} q) (ReverseLazardCarrier.bracketMap (G:=G) (q:=q))) :=
  (groupEquiv_middle (ReverseLazardCarrier.recoveredGroup (G:=G) (q:=q))).trans primeBCH_middleEquiv

theorem reverseLazard_center_iff (x : G) :
    x∈Subgroup.center G ↔ (ReverseLazardCarrier.mk x : ReverseLazardCarrier G q) ∈
      annihilator (K:=LazardField.{u} q) (ReverseLazardCarrier.bracketMap (G:=G) (q:=q)) :=
  (groupEquiv_center_iff (ReverseLazardCarrier.recoveredGroup (G:=G) (q:=q)) x).symm.trans
    (BCHGroup.val_mem_annihilator_iff_center primeBCH_halfNormal _).symm

theorem reverseLazard_derived_iff (x : G) :
    x∈commutator G ↔ (ReverseLazardCarrier.mk x : ReverseLazardCarrier G q) ∈ square (K:=LazardField.{u} q) (ReverseLazardCarrier.bracketMap (G:=G) (q:=q)) :=
  (groupEquiv_derived_iff (ReverseLazardCarrier.recoveredGroup (G:=G) (q:=q)) x).symm.trans
    (BCHGroup.val_mem_square_iff_derived primeBCH_halfNormal _).symm

theorem reverseLazard_third_iff (x : G) :
    x∈groupThirdSubgroup G ↔ (ReverseLazardCarrier.mk x : ReverseLazardCarrier G q) ∈ thirdPower (K:=LazardField.{u} q) (ReverseLazardCarrier.bracketMap (G:=G) (q:=q)) :=
  (groupEquiv_third_iff (ReverseLazardCarrier.recoveredGroup (G:=G) (q:=q)) x).symm.trans
    (BCHGroup.val_mem_third_iff_thirdSubgroup primeBCH_halfNormal _).symm

end
end InvariantsUniversality.ActiveMiddle.LazardReverse

#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.groupMiddleEquiv_actualLie
#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.reverseLazard_third_iff
#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.primeBCH_recoveredLieEquiv_bracket

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle.LazardReverse
universe u
noncomputable section

variable {G H : Type u} [Group G] [Group H]
variable [Fact (GroupClassThreeWords G)] [Fact (GroupClassThreeWords H)]
variable {q : ℕ} [Fact q.Prime]
variable [Fact (GroupExponentDivides G q)] [Fact (GroupExponentDivides H q)] [Fact (3<q)]

theorem recoveredGroup_natural (f : G→*H) (x : G) :
    BCHGroup.map (h:=ReverseLazardCarrier.bracketMap_lie) (h4:=ReverseLazardCarrier.bracketMap_fourth)
      (hq:=ReverseLazardCarrier.bracketMap_lie) (hq4:=ReverseLazardCarrier.bracketMap_fourth)
      (ha:=bch_half_square (lazardField_two_ne_zero (Fact.out : 3<q)) (lazardField_three_ne_zero (Fact.out : 3<q)))
      (ReverseLazardCarrier.map (q:=q) f) (ReverseLazardCarrier.map_bracket f)
      (ReverseLazardCarrier.recoveredGroup (q:=q) x) =
      ReverseLazardCarrier.recoveredGroup (q:=q) (f x) := rfl

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B]
variable [Module (LazardField.{u} q) A] [Module (LazardField.{u} q) B]
variable {P : A→ₗ[LazardField.{u} q]A→ₗ[LazardField.{u} q]A}
variable {Q : B→ₗ[LazardField.{u} q]B→ₗ[LazardField.{u} q]B}
variable {hP : LieLaw P} {hP₄ : FourthZero P} {hQ : LieLaw Q} {hQ₄ : FourthZero Q}

theorem recoveredLie_natural (f : A→ₗ[LazardField.{u} q]B) (hf : ∀ x y,f (P x y)=Q (f x) (f y))
    (x : ReverseLazardCarrier (PrimeLazardGroup (Fact.out : 3<q) P hP hP₄) q) :
    primeBCH_recoveredLieEquiv (p:=Q) (h:=hQ) (h4:=hQ₄)
      (ReverseLazardCarrier.map (BCHGroup.map (h:=hP) (h4:=hP₄) (hq:=hQ) (hq4:=hQ₄) f hf) x) =
      f (primeBCH_recoveredLieEquiv (p:=P) (h:=hP) (h4:=hP₄) x) := rfl

end
end InvariantsUniversality.ActiveMiddle.LazardReverse

#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.recoveredGroup_natural
#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.recoveredLie_natural

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle.LazardReverse
open Cardinal Module
open scoped Cardinal commutatorElement Classical
universe u
noncomputable section

variable {p₀ : ℕ} [Fact p₀.Prime] [Fact (3<p₀)]

def GroupHostGradeGood (p₀ : ℕ) [Fact p₀.Prime] (grade : ActiveHostGrade)
    (G : Type u) [Group G] : Prop :=
  match grade with
  | .anyAlgebra => True
  | .classThree => GroupClassThreeWords G ∧ GroupExponentDivides G p₀
  | .rankOneClassThree =>
      ∃ (hC : Fact (GroupClassThreeWords G)) (hP : Fact (GroupExponentDivides G p₀)),
        let _ := hC
        let _ := hP
        FiniteDimensional (LazardField.{u} p₀) (GroupMiddleCarrier G p₀) ∧
          finrank (LazardField.{u} p₀) (GroupMiddleCarrier G p₀)≤1

def GroupHostBudget (p₀ : ℕ) [Fact p₀.Prime] (a b n : Cardinal.{u})
    (small : Bool) (grade : ActiveHostGrade) : Prop :=
  ∃ (I : Type u) (H : I→Type u) (grp : ∀ i,Group (H i)),
    let _ := grp
    Cardinal.mk I≤n ∧ (∀ i,Cardinal.mk (H i)≤b ∧ GroupHostGradeGood p₀ grade (H i)) ∧
    ∀ (G : Type u) [Group G] [Fact (GroupClassThreeWords G)] [Fact (GroupExponentDivides G p₀)],
      Cardinal.mk G≤a → FiniteDimensional (LazardField.{u} p₀) (GroupMiddleCarrier G p₀) →
      (small=true → finrank (LazardField.{u} p₀) (GroupMiddleCarrier G p₀)≤1) →
      ∃ i,∃ f : G→*H i,Function.Injective f

def boundedGrade (internal : Bool) : ActiveHostGrade :=
  if internal then .rankOneClassThree else .classThree

variable {a b n : Cardinal.{u}} {small : Bool}

omit [Fact (3<p₀)] in
theorem groupBudget_forget (grade : ActiveHostGrade) :
    GroupHostBudget p₀ a b n small grade → GroupHostBudget p₀ a b n small .anyAlgebra := by
  rintro ⟨I,H,grp,hI,hHost,hG⟩
  exact ⟨I,H,grp,hI,fun i=>⟨(hHost i).1,True.intro⟩,hG⟩

variable {G : Type u} [Group G]

omit [Fact (3<p₀)] in
private theorem groupHost_rank_unpack {internal : Bool} (h : GroupHostGradeGood p₀ (boundedGrade internal) G) :
    ∃ (hC : Fact (GroupClassThreeWords G)) (hP : Fact (GroupExponentDivides G p₀)),
      let _ := hC
      let _ := hP
      internal=true → FiniteDimensional (LazardField.{u} p₀) (GroupMiddleCarrier G p₀) ∧ finrank (LazardField.{u} p₀) (GroupMiddleCarrier G p₀)≤1 := by
  cases internal
  · exact ⟨⟨h.1⟩,⟨h.2⟩,fun e=>Bool.noConfusion e⟩
  · obtain ⟨hC,hP,hR⟩ := h
    exact ⟨hC,hP,fun _=>hR⟩

variable [Fact (GroupClassThreeWords G)] [Fact (GroupExponentDivides G p₀)]

omit [Fact (3<p₀)] in
private theorem groupHost_rank_pack {internal : Bool}
    (h : internal=true → FiniteDimensional (LazardField.{u} p₀) (GroupMiddleCarrier G p₀) ∧ finrank (LazardField.{u} p₀) (GroupMiddleCarrier G p₀)≤1) :
    GroupHostGradeGood p₀ (boundedGrade internal) G := by
  cases internal
  · exact ⟨Fact.out,Fact.out⟩
  · exact ⟨inferInstance,inferInstance,h rfl⟩

section LieGood

variable {A : Type u} [AddCommGroup A] [Module (LazardField.{u} p₀) A] {p : A→ₗ[(LazardField.{u} p₀)]A→ₗ[(LazardField.{u} p₀)]A}

omit [Fact (3<p₀)] in
private theorem lieHost_rank_unpack {internal : Bool} (h : ActiveHostGood (boundedGrade internal) true p) :
    LieLaw p ∧ FourthZero p ∧
      (internal=true → FiniteDimensional (LazardField.{u} p₀) (ActiveMiddleCarrier p) ∧ finrank (LazardField.{u} p₀) (ActiveMiddleCarrier p)≤1) := by
  cases internal
  · exact ⟨h.1,h.2,fun e=>Bool.noConfusion e⟩
  · exact ⟨h.1,h.2.1,fun _=>h.2.2⟩

omit [Fact (3<p₀)] in
private theorem lieHost_rank_pack {internal : Bool} (h : LieLaw p) (h4 : FourthZero p)
    (hR : internal=true → FiniteDimensional (LazardField.{u} p₀) (ActiveMiddleCarrier p) ∧ finrank (LazardField.{u} p₀) (ActiveMiddleCarrier p)≤1) :
    ActiveHostGood (boundedGrade internal) true p := by
  cases internal
  · exact ⟨h,h4⟩
  · exact ⟨h,h4,hR rfl⟩

end LieGood

theorem groupBudget_iff_lieBudget (internal : Bool) :
    GroupHostBudget p₀ a b n small (boundedGrade internal) ↔
    ActiveHostBudget (LazardField.{u} p₀) a b n true small (boundedGrade internal) := by
  constructor
  · rintro ⟨I,H,grp,hI,hHost,hCover⟩
    let _ := grp
    choose cls exp hRank using (fun i=>groupHost_rank_unpack ((hHost i).2))
    let _ := cls
    let _ := exp
    let J (i : I) := ReverseLazardCarrier (H i) p₀
    let jp (i : I) := ReverseLazardCarrier.bracketMap (G:=H i) (q:=p₀)
    refine ⟨I,J,fun _=>inferInstance,fun _=>inferInstance,jp,hI,?_,?_⟩
    · intro i
      refine ⟨(Cardinal.mk_congr (ReverseLazardCarrier.carrierEquiv (G:=H i) (q:=p₀))).le.trans (hHost i).1,
        lieHost_rank_pack ReverseLazardCarrier.bracketMap_lie ReverseLazardCarrier.bracketMap_fourth ?_⟩
      intro hi
      obtain ⟨hF,hR⟩ := hRank i hi
      let _ := hF
      let e := groupMiddleEquiv_actualLie (G:=H i) (q:=p₀)
      exact ⟨FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective,e.finrank_eq ▸ hR⟩
    · intro A _ _ p hA hL h4 hF hR
      have h : LieLaw p := hL
      let G' := PrimeLazardGroup (Fact.out : 3<p₀) p h h4
      let e := primeBCH_middleEquiv (p:=p) (h:=h) (h4:=h4)
      let _ := hF
      obtain ⟨i,f,hInj⟩ := hCover G' ((Cardinal.mk_congr BCHGroup.carrierEquiv).le.trans hA)
        (FiniteDimensional.of_injective e.toLinearMap e.injective) (fun hs=>e.finrank_eq.symm ▸ hR hs)
      let E := primeBCH_recoveredLieEquiv (p:=p) (h:=h) (h4:=h4)
      let F := ReverseLazardCarrier.map (q:=p₀) f
      refine ⟨i,F.comp E.symm.toLinearMap,(ReverseLazardCarrier.map_injective f hInj).comp E.symm.injective,?_⟩
      intro x y
      change F (E.symm (p x y))=jp i (F (E.symm x)) (F (E.symm y))
      have he : E.symm (p x y)=ReverseLazardCarrier.bracketMap (E.symm x) (E.symm y) := by
        apply E.injective
        rw [LinearEquiv.apply_symm_apply,primeBCH_recoveredLieEquiv_bracket,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
      rw [he]
      exact ReverseLazardCarrier.map_bracket f _ _
  · rintro ⟨I,H,ag,sm,mul,hI,hHost,hCover⟩
    let _ := ag
    let _ := sm
    let hL (i : I) := (lieHost_rank_unpack ((hHost i).2)).1
    let h4 (i : I) := (lieHost_rank_unpack ((hHost i).2)).2.1
    let J (i : I) := PrimeLazardGroup (Fact.out : 3<p₀) (mul i) (hL i) (h4 i)
    refine ⟨I,J,fun _=>inferInstance,hI,?_,?_⟩
    · intro i
      refine ⟨(Cardinal.mk_congr (BCHGroup.carrierEquiv (p:=mul i) (h:=hL i) (h4:=h4 i))).le.trans (hHost i).1,
        groupHost_rank_pack ?_⟩
      intro hi
      obtain ⟨hF,hR⟩ := (lieHost_rank_unpack ((hHost i).2)).2.2 hi
      let _ := hF
      let e := primeBCH_middleEquiv (p:=mul i) (h:=hL i) (h4:=h4 i)
      exact ⟨FiniteDimensional.of_injective e.toLinearMap e.injective,e.finrank_eq.symm ▸ hR⟩
    · intro G _ _ _ hG hF hR
      let GR := ReverseLazardCarrier G p₀
      let X := ReverseLazardCarrier.bracketMap (G:=G) (q:=p₀)
      let e := groupMiddleEquiv_actualLie (G:=G) (q:=p₀)
      let _ := hF
      obtain ⟨i,f,hf,hfx⟩ := hCover GR X
        ((Cardinal.mk_congr ReverseLazardCarrier.carrierEquiv).le.trans hG)
        ReverseLazardCarrier.bracketMap_lie ReverseLazardCarrier.bracketMap_fourth
        (FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective) (fun hs=>e.finrank_eq ▸ hR hs)
      let F : PrimeLazardGroup (Fact.out : 3<p₀) X ReverseLazardCarrier.bracketMap_lie
          ReverseLazardCarrier.bracketMap_fourth→*J i := BCHGroup.map f hfx
      have hF' : Function.Injective F := BCHGroup.map_injective f hfx hf
      exact ⟨i,F.comp (ReverseLazardCarrier.recoveredGroup (G:=G) (q:=p₀)).toMonoidHom,
        hF'.comp (ReverseLazardCarrier.recoveredGroup (G:=G) (q:=p₀)).injective⟩

end
end InvariantsUniversality.ActiveMiddle.LazardReverse

#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.groupBudget_iff_lieBudget

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle.LazardReverse
open Cardinal Module IU.Root.Packing IU.Root.Ch17.JointGroups
open scoped Cardinal Classical commutatorElement
universe u
noncomputable section

variable {p₀ : ℕ} [Fact p₀.Prime] [Fact (3<p₀)]
variable {a b n : Cardinal.{u}}

omit [Fact (3<p₀)] in
theorem lazardField_card_le (ha : ℵ₀≤a) : Cardinal.mk (LazardField.{u} p₀)≤a :=
  (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans ha

def groupBinaryTestTable {H : Type u} [Group H] (e : H↪Slot b) :
    Array 2 b Bitslot.{u} :=
  fun v=>⟨decide (⁅Function.invFun e (v 0),Function.invFun e (v 1)⁆≠1)⟩

theorem actual_commutation_reflects_under_injective {G H : Type u} [Group G] [Group H]
    (f : G→*H) (hf : Function.Injective f) (x y : G) :
    ⁅f x,f y⁆≠1 ↔ ⁅x,y⁆≠1 := by
  rw [←map_commutatorElement f,←map_one f]
  exact not_congr hf.eq_iff

def groupBinaryGuestProduct (A : Array 2 a Bitslot.{u}) :
    BinaryGuestCarrier (LazardField.{u} p₀) a→ₗ[(LazardField.{u} p₀)]BinaryGuestCarrier (LazardField.{u} p₀) a→ₗ[(LazardField.{u} p₀)]BinaryGuestCarrier (LazardField.{u} p₀) a :=
  binaryGuestProduct A true

omit [Fact (3<p₀)] in
theorem groupBinaryGuestProduct_lie (A : Array 2 a Bitslot.{u}) : LieLaw (groupBinaryGuestProduct (p₀:=p₀) A) :=
  (binaryGuestProduct_allLaws (K:=(LazardField.{u} p₀)) A true).2.1 rfl

omit [Fact (3<p₀)] in
theorem groupBinaryGuestProduct_fourth (A : Array 2 a Bitslot.{u}) : FourthZero (groupBinaryGuestProduct (p₀:=p₀) A) :=
  (binaryGuestProduct_allLaws (K:=(LazardField.{u} p₀)) A true).2.2

abbrev GroupBinaryGuest (A : Array 2 a Bitslot.{u}) :=
  PrimeLazardGroup (Fact.out : 3<p₀) (groupBinaryGuestProduct (p₀:=p₀) A)
      (groupBinaryGuestProduct_lie A) (groupBinaryGuestProduct_fourth A)

theorem groupBinaryTest_recovers {H : Type u} [Group H] (e : H↪Slot b)
    (A : Array 2 a Bitslot.{u}) (f : GroupBinaryGuest (p₀:=p₀) A→*H) (hf : Function.Injective f) :
    ArrayReceives A (groupBinaryTestTable e) := by
  let V (s : Bool) (x : Slot a) : GroupBinaryGuest (p₀:=p₀) A := ⟨binaryGuestVertex s x⟩
  refine ⟨fun i x=>e (f (V (decide (i=1)) x)),?_⟩
  intro v
  have hinv := Function.leftInverse_invFun e.injective
  have hv : (![v 0,v 1] : Fin 2→Slot a)=v := by
    funext i
    fin_cases i <;> rfl
  apply ULift.ext
  change decide (⁅Function.invFun e (e (f (V false (v 0)))),Function.invFun e (e (f (V true (v 1))))⁆≠1) = (A v).down
  rw [hinv,hinv]
  have hr := actual_commutation_reflects_under_injective f hf (V false (v 0)) (V true (v 1))
  have hB : ⁅V false (v 0),V true (v 1)⁆≠1 ↔
      binaryGuestProduct (K:=(LazardField.{u} p₀)) A true (binaryGuestVertex false (v 0)) (binaryGuestVertex true (v 1))≠0 :=
    not_congr (BCHGroup.commutator_iff_original_bracket primeBCH_halfNormal _ _)
  have ht := (binaryGuestProduct_test (K:=(LazardField.{u} p₀)) A true (v 0) (v 1))
  rw [hv] at ht
  have hh := hr.trans (hB.trans ht)
  cases h : (A v).down with
  | false =>
    have hn : ¬ ⁅f (V false (v 0)),f (V true (v 1))⁆≠1 := fun hb=>by simpa [h] using hh.mp hb
    exact decide_eq_false hn
  | true => exact decide_eq_true (hh.mpr h)

theorem groupBudget_arbitrary_binary_lower (ha : ℵ₀≤a) (hab : a≤b)
    {small : Bool} {grade : ActiveHostGrade} (h : GroupHostBudget p₀ a b n small grade) :
    ActiveBinaryNumber a b≤n := by
  obtain ⟨I,H,grp,hI,hHost,hCover⟩ := h
  let _ := grp
  let e (i : I) : H i↪Slot b :=
    Classical.choice ((Cardinal.le_def _ _).mp ((hHost i).1.trans_eq (Cardinal.mk_ord_toType b).symm))
  let T (i : I) := groupBinaryTestTable (e i)
  have hC : ArrayCover 2 a b Bitslot.{u} (Cardinal.mk I) := by
    refine ⟨Set.range T,Cardinal.mk_range_le,?_⟩
    intro A
    let p := groupBinaryGuestProduct (p₀:=p₀) A
    let hL := groupBinaryGuestProduct_lie (p₀:=p₀) A
    let h4 := groupBinaryGuestProduct_fourth (p₀:=p₀) A
    let μ : GroupMiddleCarrier (GroupBinaryGuest (p₀:=p₀) A) p₀ ≃ₗ[LazardField.{u} p₀]
        ActiveMiddleCarrier (K:=LazardField.{u} p₀) p := primeBCH_middleEquiv (p:=p) (h:=hL) (h4:=h4)
    obtain ⟨hF,hR⟩ := binaryGuestProduct_finite_middle (K:=(LazardField.{u} p₀)) A true
    let _ : FiniteDimensional (LazardField.{u} p₀) (ActiveMiddleCarrier (K:=LazardField.{u} p₀) p) := hF
    have hr : finrank (LazardField.{u} p₀) (ActiveMiddleCarrier (K:=LazardField.{u} p₀) p)≤1 :=
      hR.le.trans (Nat.zero_le 1)
    obtain ⟨i,f,hf⟩ := hCover (GroupBinaryGuest (p₀:=p₀) A)
      ((Cardinal.mk_congr BCHGroup.carrierEquiv).le.trans (binaryGuestCarrier_card ha (lazardField_card_le (p₀:=p₀) ha)))
      (FiniteDimensional.of_injective μ.toLinearMap μ.injective) (fun _=>μ.finrank_eq.symm ▸ hr)
    exact ⟨T i,⟨i,rfl⟩,groupBinaryTest_recovers (e i) A f hf⟩
  exact ((arrayCover_iff_number (X:=Bitslot.{u}) (r:=2) ha hab _).mp hC).trans hI

theorem printed_group_active_middle_universality
    (ha : ℵ₀≤a) (hab : a≤b) {δ : Cardinal.{u}} (hδ₀ : ℵ₀≤δ) (hδ : δ≤a)
    (hBound : a≤2^δ) (hStable : b^δ=b) :
    let u := ActiveBinaryNumber a b
    (u=1 ∨ b<u) ∧
    (∀ small n, (GroupHostBudget p₀ a b n small .classThree ↔ u≤n) ∧
      (GroupHostBudget p₀ a b n small .anyAlgebra ↔ u≤n)) ∧
    (∀ n, GroupHostBudget p₀ a b n true .rankOneClassThree ↔ max 2 u≤n) := by
  have L := printed_active_middle_universality (K:=(LazardField.{u} p₀)) ha hab (lazardField_card_le (p₀:=p₀) ha) hδ₀ hδ hBound hStable
  refine ⟨L.1,?_,?_⟩
  · intro small n
    have M : GroupHostBudget p₀ a b n small .classThree ↔ ActiveBinaryNumber a b≤n :=
      (groupBudget_iff_lieBudget (p₀:=p₀) (internal:=false)).trans ((L.2.1 true small n).1)
    exact ⟨M,⟨groupBudget_arbitrary_binary_lower ha hab,fun hn=>groupBudget_forget _ (M.mpr hn)⟩⟩
  · intro n
    exact (groupBudget_iff_lieBudget (p₀:=p₀) (internal:=true)).trans (L.2.2.2 n)

theorem printed_group_universalTable_two_internal_one_external
    (ha : ℵ₀≤a) (hab : a≤b) {δ : Cardinal.{u}} (hδ₀ : ℵ₀≤δ) (hδ : δ≤a)
    (hBound : a≤2^δ) (hStable : b^δ=b) (hU : ActiveBinaryNumber a b=1) :
    GroupHostBudget p₀ a b 2 true .rankOneClassThree ∧
    ¬ GroupHostBudget p₀ a b 1 true .rankOneClassThree ∧
    GroupHostBudget p₀ a b 1 true .classThree ∧
    ¬ GroupHostBudget p₀ a b 0 true .anyAlgebra := by
  have h := printed_group_active_middle_universality (p₀:=p₀) ha hab hδ₀ hδ hBound hStable
  have h2 := h.2.2 2
  have h1 := h.2.2 1
  have he := (h.2.1 true 1).1
  have hz := (h.2.1 true 0).2
  rw [hU] at h2 h1 he hz
  exact ⟨h2.mpr (max_le le_rfl (by norm_num)),fun h=> (not_le_of_gt (by norm_num : (1:Cardinal.{u})<2))
    ((le_max_left _ _).trans (h1.mp h)),he.mpr le_rfl,fun h=> (not_le_of_gt zero_lt_one) (hz.mp h)⟩

end
end InvariantsUniversality.ActiveMiddle.LazardReverse

#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.groupBudget_arbitrary_binary_lower
#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.printed_group_active_middle_universality
#print axioms InvariantsUniversality.ActiveMiddle.LazardReverse.printed_group_universalTable_two_internal_one_external
