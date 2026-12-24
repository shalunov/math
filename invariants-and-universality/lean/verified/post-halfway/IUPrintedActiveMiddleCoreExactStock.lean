module
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical BigOperators
universe u
noncomputable section

variable (K V W D : Type u) [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D]

structure MixedForms where
  bracket : V →ₗ[K] V →ₗ[K] W
  left : V →ₗ[K] W →ₗ[K] D
  right : W →ₗ[K] V →ₗ[K] D
  spans : Submodule.span K (Set.range (fun p : V×V=>bracket p.1 p.2)) = ⊤
  detects : ∀ w, (∀ x,left x w=0) → (∀ x,right w x=0) → w=0

namespace MixedForms

variable {K V W D}
variable (M : MixedForms K V W D)

def AssociativeCore : Prop :=
  ∀ x y z, M.right (M.bracket x y) z = M.left x (M.bracket y z)

def LieCore : Prop :=
  (∀ x, M.bracket x x=0) ∧ (∀ x w,M.left x w = -M.right w x) ∧
  (∀ x y z,M.left x (M.bracket y z) =
    M.right (M.bracket x y) z + M.left y (M.bracket x z))

def thirdOutput : Submodule K D :=
  Submodule.span K (Set.range (fun p : V×W=>M.left p.1 p.2) ∪
    Set.range (fun p : W×V=>M.right p.1 p.2))

theorem left_mem_thirdOutput (x : V) (w : W) :
    M.left x w∈M.thirdOutput := Submodule.subset_span (Or.inl ⟨(x,w),rfl⟩)

theorem right_mem_thirdOutput (w : W) (x : V) :
    M.right w x∈M.thirdOutput := Submodule.subset_span (Or.inr ⟨(w,x),rfl⟩)

variable {I : Type u} [Fintype I]
def rangedNamedOutputs (s t : I→V) : ((I→W) × (I→W)) →ₗ[K] D :=
  (∑ i,(M.right.flip (t i)).comp (LinearMap.proj i)).coprod
    (∑ i,(M.left (s i)).comp (LinearMap.proj i))

theorem rangedNamedOutputs_right (s t : I→V) (i : I) (w : W) :
    M.right w (t i) ∈ LinearMap.range (M.rangedNamedOutputs s t) := by
  refine ⟨(Pi.single i w,0),?_⟩
  simp only [rangedNamedOutputs,LinearMap.coprod_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,LinearMap.flip_apply,map_zero,add_zero]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hne
    rw [Pi.single_eq_of_ne hne,map_zero,LinearMap.zero_apply]
  · simp

theorem rangedNamedOutputs_left (s t : I→V) (i : I) (w : W) :
    M.left (s i) w ∈ LinearMap.range (M.rangedNamedOutputs s t) := by
  refine ⟨(0,Pi.single i w),?_⟩
  simp only [rangedNamedOutputs,LinearMap.coprod_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,map_zero,zero_add]
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hne
    rw [Pi.single_eq_of_ne hne,map_zero]
  · simp

theorem range_contains_thirdOutput (s t : I→V) (g : Basis I K W)
    (hb : ∀ i,g i=M.bracket (s i) (t i)) (h : M.AssociativeCore ∨ M.LieCore) :
    M.thirdOutput ≤ LinearMap.range (M.rangedNamedOutputs s t) := by
  apply Submodule.span_le.mpr
  rintro z (⟨⟨x,w⟩,rfl⟩|⟨⟨w,x⟩,rfl⟩)
  · change M.left x w ∈ _
    rw [←g.sum_repr w,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul,hb]
    apply Submodule.smul_mem
    rcases h with ha|hl
    · rw [←ha]
      exact M.rangedNamedOutputs_right s t i _
    · rw [hl.2.2]
      exact Submodule.add_mem _ (M.rangedNamedOutputs_right s t i _) (M.rangedNamedOutputs_left s t i _)
  · have hw : (M.right.flip x) w = ∑ i, (g.repr w i) • M.right (g i) x := by
      nth_rw 1 [←g.sum_repr w]
      simp only [map_sum,map_smul,LinearMap.flip_apply]
    change (M.right.flip x) w ∈ _
    rw [hw]
    apply Submodule.sum_mem
    intro i _
    rw [hb]
    apply Submodule.smul_mem
    rcases h with ha|hl
    · rw [ha]
      exact M.rangedNamedOutputs_left s t i _
    · rw [←neg_eq_iff_eq_neg.mpr (hl.2.1 x _),hl.2.2]
      exact Submodule.neg_mem _ (Submodule.add_mem _ (M.rangedNamedOutputs_right s t i _)
        (M.rangedNamedOutputs_left s t i _))

theorem thirdOutput_finite_bound [FiniteDimensional K W] (h : M.AssociativeCore ∨ M.LieCore) :
    FiniteDimensional K M.thirdOutput ∧ Module.finrank K M.thirdOutput ≤ 2*(Module.finrank K W)^2 := by
  let g := Basis.ofSpan (top_le_iff.mpr M.spans)
  let _ := FiniteDimensional.fintypeBasisIndex g
  have hGen (i : _) : ∃ p : V×V, M.bracket p.1 p.2=g i :=
    Basis.ofSpan_subset (top_le_iff.mpr M.spans) ⟨i,rfl⟩
  let s (i : _) := (hGen i).choose.1
  let t (i : _) := (hGen i).choose.2
  have hb (i : _) : g i=M.bracket (s i) (t i) := (hGen i).choose_spec.symm
  have ht := M.range_contains_thirdOutput s t g hb h
  have hf := FiniteDimensional.of_injective (Submodule.inclusion ht) (Submodule.inclusion_injective ht)
  refine ⟨hf,?_⟩
  have h1 := Submodule.finrank_mono ht
  have h2 := LinearMap.finrank_range_le (M.rangedNamedOutputs s t)
  refine h1.trans (h2.trans_eq ?_)
  rw [Module.finrank_prod,Module.finrank_pi_fintype]
  simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]
  rw [←Module.finrank_eq_card_basis g,pow_two,two_mul]

end MixedForms
end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.MixedForms.thirdOutput_finite_bound


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical BigOperators
noncomputable section

variable {K V W D : Type u} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D]

namespace MixedForms
variable (M : MixedForms K V W D)

def FixedOnW (x : V) : Prop :=
  (∀ w,M.left x w=0) ∧ (∀ w,M.right w x=0)

theorem bracket_vanishing_on_fixed (h : M.AssociativeCore ∨ M.LieCore) {x y : V}
    (hx : M.FixedOnW x) (hy : M.FixedOnW y) : M.bracket x y=0 := by
  apply M.detects
  · intro z
    rcases h with ha|hl
    · rw [←ha,hy.2]
    · rw [hl.2.2,hy.2,hx.1,zero_add]
  · intro z
    rcases h with ha|hl
    · rw [ha,hx.1]
    · rw [←neg_eq_iff_eq_neg.mpr (hl.2.1 z _),hl.2.2,hy.2,hx.1,zero_add,neg_zero]

def topLeft (x : V) : W→ₗ[K] M.thirdOutput :=
  (M.left x).codRestrict _ (fun w=>M.left_mem_thirdOutput x w)

def topRight (x : V) : W→ₗ[K] M.thirdOutput :=
  (M.right.flip x).codRestrict _ (fun w=>M.right_mem_thirdOutput w x)

variable {I : Type v} (b : Basis I K W)

def actionChecks : V →ₗ[K] ((I → M.thirdOutput) × (I → M.thirdOutput)) :=
  (LinearMap.pi (fun i=>(M.left.flip (b i)).codRestrict _ (fun x=>M.left_mem_thirdOutput x (b i)))).prod
  (LinearMap.pi (fun i=>(M.right (b i)).codRestrict _ (fun x=>M.right_mem_thirdOutput (b i) x)))

theorem actionChecks_zero_iff (x : V) : M.actionChecks b x=0 ↔ M.FixedOnW x := by
  constructor
  · intro h
    constructor
    · have h0 : M.left x = 0 := by
        apply b.ext
        intro i
        have hi := congrArg (fun p : (I→M.thirdOutput)×(I→M.thirdOutput)=>(p.1 i).val) h
        exact hi
      exact fun w=>DFunLike.congr_fun h0 w
    · have h0 : M.right.flip x = 0 := by
        apply b.ext
        intro i
        have hi := congrArg (fun p : (I→M.thirdOutput)×(I→M.thirdOutput)=>(p.2 i).val) h
        exact hi
      exact fun w=>DFunLike.congr_fun h0 w
  · intro h
    apply Prod.ext
    · funext i
      exact Subtype.ext (h.1 (b i))
    · funext i
      exact Subtype.ext (h.2 (b i))

end MixedForms
end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.MixedForms.actionChecks_zero_iff


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K V W D : Type u} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D]

namespace MixedForms
variable (M : MixedForms K V W D)

structure NullCut where
  kernel : Submodule K V
  finite : FiniteDimensional K (V ⧸ kernel)
  noActions : ∀ x∈kernel,M.FixedOnW x
  noBracket : ∀ x∈kernel,∀ y,M.bracket x y=0 ∧ M.bracket y x=0

theorem finite_nullCut [FiniteDimensional K W] (h : M.AssociativeCore ∨ M.LieCore) :
    Nonempty M.NullCut := by
  let : FiniteDimensional K M.thirdOutput := (M.thirdOutput_finite_bound h).1
  let b := Module.finBasis K W
  let A := M.actionChecks b
  have : FiniteDimensional K A.range := inferInstance
  let c := Module.finBasis K A.range
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hg₁ (x : V) : A (g (A.rangeRestrict x)) = A x := by
    exact congrArg Subtype.val (LinearMap.congr_fun hg (A.rangeRestrict x))
  let f := A.prod ((LinearMap.pi (fun i=>M.bracket.flip (g (c i)))).prod
    (LinearMap.pi (fun i=>M.bracket (g (c i)))))
  let N := LinearMap.ker f
  have hN : FiniteDimensional K (V ⧸ N) :=
    FiniteDimensional.of_injective f.quotKerEquivRange.toLinearMap f.quotKerEquivRange.injective
  refine ⟨⟨N,hN,?_,?_⟩⟩
  · intro x hx
    exact (M.actionChecks_zero_iff b x).mp (congrArg Prod.fst (LinearMap.mem_ker.mp hx))
  · intro x hx y
    have h0 : f x=0 := LinearMap.mem_ker.mp hx
    have hxA : A x=0 := congrArg Prod.fst h0
    have hx0 := (M.actionChecks_zero_iff b x).mp hxA
    let z := g (A.rangeRestrict y)
    have hDiff : A (y-z)=0 := by rw [map_sub,hg₁,sub_self]
    have hz0 := (M.actionChecks_zero_iff b (y-z)).mp hDiff
    have h1 : (M.bracket x).comp g = 0 := by
      apply c.ext
      intro i
      have hi := congrArg (fun p=>p.2.1 i) h0
      exact hi
    have h2 : (M.bracket.flip x).comp g = 0 := by
      apply c.ext
      intro i
      have hi := congrArg (fun p=>p.2.2 i) h0
      exact hi
    have hz1 : M.bracket x z=0 := DFunLike.congr_fun h1 (A.rangeRestrict y)
    have hz2 : M.bracket z x=0 := DFunLike.congr_fun h2 (A.rangeRestrict y)
    have e : y-z+z=y := sub_add_cancel _ _
    constructor
    · conv_lhs => rw [←e]
      rw [map_add,M.bracket_vanishing_on_fixed h hx0 hz0,hz1,zero_add]
    · change M.bracket.flip x y=0
      conv_lhs => rw [←e]
      rw [map_add]
      change M.bracket (y-z) x + M.bracket z x=0
      rw [M.bracket_vanishing_on_fixed h hz0 hx0,hz2,zero_add]

end MixedForms
end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.MixedForms.finite_nullCut


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

section Generic
variable {K X Y Z : Type u} [Field K] [AddCommGroup X] [Module K X]
variable [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

def bilinearInto (B : X→ₗ[K] Y→ₗ[K] Z) (S : Submodule K Z) (h : ∀ x y,B x y∈S) :
    X→ₗ[K]Y→ₗ[K]S where
  toFun x := (B x).codRestrict S (h x)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change B (x+y) z = B x z + B y z
    rw [map_add,LinearMap.add_apply]
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    change B (c • x) z = c • B x z
    rw [map_smul,LinearMap.smul_apply]

theorem bilinearInto_apply (B : X→ₗ[K] Y→ₗ[K] Z) (S : Submodule K Z) (h : ∀ x y,B x y∈S) (x : X) (y : Y) :
    (bilinearInto B S h x y).val = B x y := rfl

end Generic

variable {K V W D : Type u} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D]

namespace MixedForms.NullCut
variable {M : MixedForms K V W D} (C : M.NullCut)

def leftOnCut : (V ⧸ C.kernel)→ₗ[K]W→ₗ[K]M.thirdOutput :=
  C.kernel.liftQ (bilinearInto M.left M.thirdOutput M.left_mem_thirdOutput)
    (fun x hx=>LinearMap.mem_ker.mpr (LinearMap.ext fun w=>Subtype.ext ((C.noActions x hx).1 w)))

def rightOnCut : W→ₗ[K](V ⧸ C.kernel)→ₗ[K]M.thirdOutput :=
  (C.kernel.liftQ (bilinearInto M.right.flip M.thirdOutput (fun x w=>M.right_mem_thirdOutput w x))
    (fun x hx=>LinearMap.mem_ker.mpr (LinearMap.ext fun w=>Subtype.ext ((C.noActions x hx).2 w)))).flip

def firstBracket : (V ⧸ C.kernel)→ₗ[K]V→ₗ[K]W :=
  C.kernel.liftQ M.bracket (fun x hx=>LinearMap.mem_ker.mpr (LinearMap.ext fun y=>(C.noBracket x hx y).1))

def bracketOnCut : (V ⧸ C.kernel)→ₗ[K](V ⧸ C.kernel)→ₗ[K]W :=
  (C.kernel.liftQ (C.firstBracket.flip) (by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := C.kernel.mkQ_surjective z
    exact (C.noBracket x hx y).2)).flip

theorem leftOnCut_read (x : V) (w : W) :
    (C.leftOnCut (C.kernel.mkQ x) w).val=M.left x w := rfl

theorem rightOnCut_read (w : W) (x : V) :
    (C.rightOnCut w (C.kernel.mkQ x)).val=M.right w x := rfl

theorem bracketOnCut_read (x y : V) :
    C.bracketOnCut (C.kernel.mkQ x) (C.kernel.mkQ y) = M.bracket x y := rfl

def quotientForms : MixedForms K (V ⧸ C.kernel) W M.thirdOutput where
  bracket := C.bracketOnCut
  left := C.leftOnCut
  right := C.rightOnCut
  spans := by
    apply le_antisymm le_top
    rw [←M.spans]
    apply Submodule.span_mono
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact ⟨(C.kernel.mkQ x,C.kernel.mkQ y),C.bracketOnCut_read x y⟩
  detects w hl hr := M.detects w
    (fun x=>congrArg Subtype.val (hl (C.kernel.mkQ x)))
    (fun x=>congrArg Subtype.val (hr (C.kernel.mkQ x)))

theorem quotientForms_assoc (h : M.AssociativeCore) : C.quotientForms.AssociativeCore := by
  intro x y z
  obtain ⟨x,rfl⟩ := C.kernel.mkQ_surjective x
  obtain ⟨y,rfl⟩ := C.kernel.mkQ_surjective y
  obtain ⟨z,rfl⟩ := C.kernel.mkQ_surjective z
  exact Subtype.ext (h x y z)

theorem quotientForms_lie (h : M.LieCore) : C.quotientForms.LieCore := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := C.kernel.mkQ_surjective x
    exact h.1 x
  · intro x w
    obtain ⟨x,rfl⟩ := C.kernel.mkQ_surjective x
    exact Subtype.ext (h.2.1 x w)
  · intro x y z
    obtain ⟨x,rfl⟩ := C.kernel.mkQ_surjective x
    obtain ⟨y,rfl⟩ := C.kernel.mkQ_surjective y
    obtain ⟨z,rfl⟩ := C.kernel.mkQ_surjective z
    exact Subtype.ext (h.2.2 x y z)

end MixedForms.NullCut
end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.MixedForms.NullCut.quotientForms_lie


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K A : Type u} [Field K] [AddCommGroup A] [Module K A]

def AssociativeLaw (p : A→ₗ[K]A→ₗ[K]A) : Prop :=
  ∀ x y z,p (p x y) z=p x (p y z)

def LieLaw (p : A→ₗ[K]A→ₗ[K]A) : Prop :=
  (∀ x,p x x=0) ∧ ∀ x y z,p x (p y z)=p (p x y) z+p y (p x z)

def FourthZero (p : A→ₗ[K]A→ₗ[K]A) : Prop :=
  ∀ w x y z,p (p (p w x) y) z=0

def thirdPower (p : A→ₗ[K]A→ₗ[K]A) : Submodule K A :=
  Submodule.span K (Set.range (fun x : A×A×A=>p (p x.1 x.2.1) x.2.2) ∪
    Set.range (fun x : A×A×A=>p x.1 (p x.2.1 x.2.2)))

variable {V W D : Type u} [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D]

namespace MixedForms
variable (M : MixedForms K V W D)
variable (F : V→ₗ[K]V→ₗ[K]D)

def readV : (V×W×D)→ₗ[K]V := LinearMap.fst K V (W×D)

def readW : (V×W×D)→ₗ[K]W :=
  (LinearMap.fst K W D).comp (LinearMap.snd K V (W×D))

def putD (_M : MixedForms K V W D) : D→ₗ[K](V×W×D) :=
  (LinearMap.inr K V (W×D)).comp (LinearMap.inr K W D)

def leftProduct (x : V×W×D) : (V×W×D)→ₗ[K](V×W×D) :=
  (0 : (V×W×D)→ₗ[K]V).prod
    (((M.bracket x.1).comp readV).prod
      (((F x.1).comp readV) + (M.left x.1).comp readW + (M.right x.2.1).comp readV))

def productWith : (V×W×D)→ₗ[K](V×W×D)→ₗ[K](V×W×D) where
  toFun := M.leftProduct F
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · simp [leftProduct]
    · apply Prod.ext
      · simp [leftProduct,readV,LinearMap.add_apply]
      · change F (x.1+y.1) z.1 + M.left (x.1+y.1) z.2.1 + M.right (x.2.1+y.2.1) z.1 =
          (F x.1 z.1 + M.left x.1 z.2.1 + M.right x.2.1 z.1) +
          (F y.1 z.1 + M.left y.1 z.2.1 + M.right y.2.1 z.1)
        simp only [map_add,LinearMap.add_apply]
        abel
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    apply Prod.ext
    · simp [leftProduct]
    · apply Prod.ext
      · simp [leftProduct,readV,LinearMap.smul_apply]
      · simp [leftProduct,readV,readW,LinearMap.smul_apply,smul_add]

theorem productWith_apply (x y : V×W×D) :
    M.productWith F x y =
      (0,M.bracket x.1 y.1,F x.1 y.1+M.left x.1 y.2.1+M.right x.2.1 y.1) := rfl

theorem productWith_leftTriple (x y z : V×W×D) :
    M.productWith F (M.productWith F x y) z=M.putD (M.right (M.bracket x.1 y.1) z.1) := by
  rw [productWith_apply,productWith_apply]
  simp [putD]

theorem productWith_rightTriple (x y z : V×W×D) :
    M.productWith F x (M.productWith F y z)=M.putD (M.left x.1 (M.bracket y.1 z.1)) := by
  rw [productWith_apply,productWith_apply]
  simp [putD]

theorem productWith_associative (h : M.AssociativeCore) : AssociativeLaw (M.productWith F) := by
  intro x y z
  rw [productWith_leftTriple,productWith_rightTriple,h]

theorem productWith_lie (h : M.LieCore) (hF : ∀ x,F x x=0) : LieLaw (M.productWith F) := by
  refine ⟨?_,?_⟩
  · intro x
    rw [productWith_apply,h.1,hF,h.2.1,zero_add,neg_add_cancel]
    rfl
  · intro x y z
    rw [productWith_rightTriple,productWith_leftTriple,productWith_rightTriple,←map_add,h.2.2]

theorem productWith_fourth : FourthZero (M.productWith F) := by
  intro w x y z
  rw [productWith_leftTriple,productWith_apply]
  simp [putD]

theorem productWith_exact_third :
    thirdPower (M.productWith F) = Submodule.map M.putD M.thirdOutput := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ (⟨⟨x,y,z⟩,rfl⟩|⟨⟨x,y,z⟩,rfl⟩)
    · change M.productWith F (M.productWith F x y) z ∈ _
      rw [productWith_leftTriple]
      exact Submodule.mem_map_of_mem (M.right_mem_thirdOutput _ _)
    · change M.productWith F x (M.productWith F y z) ∈ _
      rw [productWith_rightTriple]
      exact Submodule.mem_map_of_mem (M.left_mem_thirdOutput _ _)
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ (⟨⟨v,w⟩,rfl⟩|⟨⟨w,v⟩,rfl⟩)
    · change M.putD (M.left v w)∈thirdPower (M.productWith F)
      have hw : w∈Submodule.span K (Set.range (fun p : V×V=>M.bracket p.1 p.2)) := M.spans.symm ▸ Submodule.mem_top
      refine Submodule.span_induction (p:=fun x _=>M.putD (M.left v x)∈thirdPower (M.productWith F))
        ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨⟨y,z⟩,rfl⟩
        exact Submodule.subset_span (Or.inr ⟨((v,0,0),(y,0,0),(z,0,0)),M.productWith_rightTriple F _ _ _⟩)
      · rw [map_zero,map_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        rw [map_smul,map_smul]; exact Submodule.smul_mem _ c hx
    · change M.putD (M.right w v)∈thirdPower (M.productWith F)
      have hw : w∈Submodule.span K (Set.range (fun p : V×V=>M.bracket p.1 p.2)) := M.spans.symm ▸ Submodule.mem_top
      refine Submodule.span_induction (p:=fun x _=>M.putD (M.right.flip v x)∈thirdPower (M.productWith F))
        ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨⟨x,y⟩,rfl⟩
        exact Submodule.subset_span (Or.inl ⟨((x,0,0),(y,0,0),(v,0,0)),M.productWith_leftTriple F _ _ _⟩)
      · rw [map_zero,map_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        rw [map_smul,map_smul]; exact Submodule.smul_mem _ c hx

end MixedForms
end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.MixedForms.productWith_exact_third


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K A : Type u} [Field K] [AddCommGroup A] [Module K A]

theorem LieLaw.antisymmetric {p : A→ₗ[K]A→ₗ[K]A} (h : LieLaw p) (x y : A) :
    p x y=-(p y x) := by
  have h0 := h.1 (x+y)
  simp only [map_add,LinearMap.add_apply,h.1,zero_add,add_zero] at h0
  calc
    p x y = p y x + p x y - p y x := by abel
    _ = _ := by rw [h0,zero_sub]

def annihilator (p : A→ₗ[K]A→ₗ[K]A) : Submodule K A where
  carrier := {x | ∀ y,p x y=0 ∧ p y x=0}
  zero_mem' y := ⟨by rw [map_zero,LinearMap.zero_apply],map_zero _⟩
  add_mem' := by
    intro x z hx hz y
    exact ⟨by rw [map_add,LinearMap.add_apply,(hx y).1,(hz y).1,zero_add],
      by rw [map_add,(hx y).2,(hz y).2,zero_add]⟩
  smul_mem' := by
    intro c x hx y
    exact ⟨by rw [map_smul,LinearMap.smul_apply,(hx y).1,smul_zero],
      by rw [map_smul,(hx y).2,smul_zero]⟩

theorem annihilator_test {p : A→ₗ[K]A→ₗ[K]A} {x : A} (hx : x∈annihilator p) (y : A) :
    p x y=0 ∧ p y x=0 :=
  hx y

def square (p : A→ₗ[K]A→ₗ[K]A) : Submodule K A :=
  Submodule.span K (Set.range (fun x : A×A=>p x.1 x.2))

theorem product_mem_square (p : A→ₗ[K]A→ₗ[K]A) (x y : A) : p x y∈square p :=
  Submodule.subset_span ⟨(x,y),rfl⟩

def centralSquare (p : A→ₗ[K]A→ₗ[K]A) : Submodule K (square p) :=
  (annihilator p).comap (square p).subtype

theorem rawLeftTriple_annihilates {p : A→ₗ[K]A→ₗ[K]A} (h : AssociativeLaw p ∨ LieLaw p)
    (h4 : FourthZero p) (x y z : A) :
    p (p x y) z ∈ annihilator p := by
  intro w
  refine ⟨h4 x y z w,?_⟩
  rcases h with ha|hl
  · rw [←ha,←ha,h4]
  · rw [hl.antisymmetric w _,h4,neg_zero]

theorem rawRightTriple_annihilates {p : A→ₗ[K]A→ₗ[K]A} (h : AssociativeLaw p ∨ LieLaw p)
    (h4 : FourthZero p) (x y z : A) :
    p x (p y z) ∈ annihilator p := by
  rcases h with ha|hl
  · rw [←ha]
    exact rawLeftTriple_annihilates (Or.inl ha) h4 _ _ _
  · rw [hl.antisymmetric x _]
    exact Submodule.neg_mem _ (rawLeftTriple_annihilates (Or.inr hl) h4 _ _ _)

theorem square_left_annihilates {p : A→ₗ[K]A→ₗ[K]A} (h : AssociativeLaw p ∨ LieLaw p)
    (h4 : FourthZero p) {x : A} (hx : x∈square p) (y : A) :
    p x y ∈ annihilator p := by
  refine Submodule.span_induction (p:=fun x _=>p.flip y x∈annihilator p) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨s,t⟩,rfl⟩
    exact rawLeftTriple_annihilates h h4 _ _ _
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [map_smul]; exact Submodule.smul_mem _ c ha

theorem square_right_annihilates {p : A→ₗ[K]A→ₗ[K]A} (h : AssociativeLaw p ∨ LieLaw p)
    (h4 : FourthZero p) {y : A} (hy : y∈square p) (x : A) :
    p x y ∈ annihilator p := by
  refine Submodule.span_induction (p:=fun y _=>p x y∈annihilator p) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨⟨s,t⟩,rfl⟩
    exact rawRightTriple_annihilates h h4 _ _ _
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha
    rw [map_smul]; exact Submodule.smul_mem _ c ha

theorem square_square_zero {p : A→ₗ[K]A→ₗ[K]A} (h : AssociativeLaw p ∨ LieLaw p)
    (h4 : FourthZero p) {x y : A} (hx : x∈square p) (hy : y∈square p) :
    p x y=0 := by
  refine Submodule.span_induction (p:=fun y _=>p x y=0) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨⟨s,t⟩,rfl⟩
    change p x (p s t)=0
    rcases h with ha|hl
    · rw [←ha]
      exact (annihilator_test (square_left_annihilates (Or.inl ha) h4 hx s) t).1
    · rw [hl.2,(annihilator_test (square_left_annihilates (Or.inr hl) h4 hx s) t).1,
        (annihilator_test (square_left_annihilates (Or.inr hl) h4 hx t) s).2,zero_add]
  · exact map_zero _
  · intro a b _ _ ha hb
    rw [map_add,ha,hb,zero_add]
  · intro c a _ ha
    rw [map_smul,ha,smul_zero]

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.square_square_zero


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K A : Type u} [Field K] [AddCommGroup A] [Module K A]

structure LayerSplit (p : A→ₗ[K]A→ₗ[K]A) where
  outer : Submodule K A
  outerCompl : IsCompl outer (square p)
  middle : Submodule K (square p)
  middleCompl : IsCompl middle (centralSquare p)

theorem layerSplit_exists (p : A→ₗ[K]A→ₗ[K]A) : Nonempty (LayerSplit p) := by
  obtain ⟨V,hV⟩ := (square p).exists_isCompl
  obtain ⟨W,hW⟩ := (centralSquare p).exists_isCompl
  exact ⟨⟨V,hV.symm,W,hW.symm⟩⟩

namespace LayerSplit
variable {p : A→ₗ[K]A→ₗ[K]A} (S : LayerSplit p)

abbrev Central (_S : LayerSplit p) := centralSquare p

def joinMiddle : (S.middle×S.Central)≃ₗ[K]square p :=
  Submodule.prodEquivOfIsCompl _ _ S.middleCompl

def joinOuter : (S.outer×square p)≃ₗ[K]A :=
  Submodule.prodEquivOfIsCompl _ _ S.outerCompl

def join : (S.outer×S.middle×S.Central)≃ₗ[K]A :=
  (LinearEquiv.refl K S.outer).prodCongr S.joinMiddle ≪≫ₗ S.joinOuter

def middleEquivQuotient : (square p ⧸ centralSquare p)≃ₗ[K]S.middle :=
  Submodule.quotientEquivOfIsCompl _ _ S.middleCompl.symm

def inV : S.outer →ₗ[K] A := S.outer.subtype

def inW : S.middle →ₗ[K] A := (square p).subtype.comp S.middle.subtype

def inD : S.Central →ₗ[K] A := (square p).subtype.comp (centralSquare p).subtype

theorem join_apply (x : S.outer × S.middle × S.Central) :
    S.join x = S.inV x.1 + (S.inW x.2.1 + S.inD x.2.2) := rfl

theorem inW_square (w : S.middle) : S.inW w∈square p := w.val.property

theorem inD_ann (d : S.Central) : S.inD d∈annihilator p := d.property

def inputProduct : S.outer→ₗ[K]S.outer→ₗ[K]square p :=
  bilinearInto (p.compl₁₂ S.inV S.inV) _ (fun _ _=>product_mem_square _ _ _)

def B : S.outer→ₗ[K]S.outer→ₗ[K]S.middle :=
  S.inputProduct.compr₂ ((LinearMap.fst K S.middle S.Central).comp S.joinMiddle.symm.toLinearMap)

def F : S.outer→ₗ[K]S.outer→ₗ[K]S.Central :=
  S.inputProduct.compr₂ ((LinearMap.snd K S.middle S.Central).comp S.joinMiddle.symm.toLinearMap)

def L (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p) :
    S.outer→ₗ[K]S.middle→ₗ[K]S.Central :=
  bilinearInto (bilinearInto (p.compl₁₂ S.inV S.inW) (square p)
      (fun _ _=>product_mem_square _ _ _)) _
    (fun x w=>square_right_annihilates h h4 (S.inW_square w) (S.inV x))

def R (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p) :
    S.middle→ₗ[K]S.outer→ₗ[K]S.Central :=
  bilinearInto (bilinearInto (p.compl₁₂ S.inW S.inV) (square p)
      (fun _ _=>product_mem_square _ _ _)) _
    (fun w x=>square_left_annihilates h h4 (S.inW_square w) (S.inV x))

theorem inputProduct_read (x y : S.outer) :
    p (S.inV x) (S.inV y) = S.inW (S.B x y) + S.inD (S.F x y) := by
  let a := S.inputProduct x y
  exact congrArg Subtype.val (S.joinMiddle.apply_symm_apply a).symm

theorem L_read (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p) (x : S.outer) (w : S.middle) :
    p (S.inV x) (S.inW w)=S.inD (S.L h h4 x w) := rfl

theorem R_read (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p) (w : S.middle) (x : S.outer) :
    p (S.inW w) (S.inV x)=S.inD (S.R h h4 w x) := rfl

theorem joins_product (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p)
    (x y : S.outer×S.middle×S.Central) :
    p (S.join x) (S.join y) =
      S.join (0,S.B x.1 y.1,S.F x.1 y.1 + S.L h h4 x.1 y.2.1 + S.R h h4 x.2.1 y.1) := by
  have hl (z : A) : p (S.inD x.2.2) z=0 := (annihilator_test (S.inD_ann _) z).1
  have hr (z : A) : p z (S.inD y.2.2)=0 := (annihilator_test (S.inD_ann _) z).2
  have hww : p (S.inW x.2.1) (S.inW y.2.1)=0 :=
    square_square_zero h h4 (S.inW_square _) (S.inW_square _)
  simp [join_apply,hl,hr,hww,S.inputProduct_read,S.L_read h h4,S.R_read h h4]
  abel

end LayerSplit
end
end InvariantsUniversality.ActiveMiddle


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

variable {K A : Type u} [Field K] [AddCommGroup A] [Module K A]

namespace LayerSplit
variable {p : A→ₗ[K]A→ₗ[K]A} (S : LayerSplit p)

def projectW : A→ₗ[K]S.middle :=
  (LinearMap.fst K S.middle S.Central).comp
    ((LinearMap.snd K S.outer (S.middle×S.Central)).comp S.join.symm.toLinearMap)

theorem projectW_join (x : S.outer×S.middle×S.Central) :
    S.projectW (S.join x)=x.2.1 := by
  change (S.join.symm (S.join x)).2.1=x.2.1
  rw [LinearEquiv.symm_apply_apply]

theorem middleSpans (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p) :
    Submodule.span K (Set.range (fun q : S.outer×S.outer=>S.B q.1 q.2))=⊤ := by
  let U : Submodule K S.middle := Submodule.span K (Set.range (fun q : S.outer×S.outer=>S.B q.1 q.2))
  have hS : square p≤U.comap S.projectW := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    obtain ⟨x,rfl⟩ := S.join.surjective x
    obtain ⟨y,rfl⟩ := S.join.surjective y
    change S.projectW (p (S.join x) (S.join y))∈U
    rw [S.joins_product h h4,S.projectW_join]
    exact Submodule.subset_span ⟨(x.1,y.1),rfl⟩
  apply top_unique
  intro w _
  have hw := hS (S.inW_square w)
  change S.projectW (S.inW w)∈U at hw
  have hw' : S.projectW (S.inW w)=w := by
    have he : S.join (0,w,0)=S.inW w := by simp [S.join_apply]
    rw [←he,S.projectW_join]
  rwa [hw'] at hw

theorem middleDetects (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p)
    (w : S.middle) (hl : ∀ x,S.L h h4 x w=0) (hr : ∀ x,S.R h h4 w x=0) :
    w=0 := by
  have hwann : S.inW w ∈ annihilator p := by
    intro x
    obtain ⟨x,rfl⟩ := S.join.surjective x
    have hw : S.join (0,w,0)=S.inW w := by simp [S.join_apply]
    rw [←hw,S.joins_product h h4 (0,w,0) x,S.joins_product h h4 x (0,w,0)]
    simp [hl,hr]
  have hh : w.val ∈ S.middle ⊓ S.Central := ⟨w.property,hwann⟩
  rw [S.middleCompl.disjoint.eq_bot,Submodule.mem_bot] at hh
  exact Subtype.ext hh

def actualMixedForms (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p) :
    MixedForms K S.outer S.middle S.Central where
  bracket := S.B
  left := S.L h h4
  right := S.R h h4
  spans := S.middleSpans h h4
  detects := S.middleDetects h h4

theorem multiplication_intertwines (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p)
    (x y : S.outer×S.middle×S.Central) :
    S.join ((S.actualMixedForms h h4).productWith S.F x y)=p (S.join x) (S.join y) := by
  exact (S.joins_product h h4 x y).symm

theorem actualProduct_assoc (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p) (ha : AssociativeLaw p) :
    AssociativeLaw ((S.actualMixedForms h h4).productWith S.F) := by
  intro x y z
  apply S.join.injective
  simp only [multiplication_intertwines]
  exact ha _ _ _

theorem actualProduct_lie (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p) (hl : LieLaw p) :
    LieLaw ((S.actualMixedForms h h4).productWith S.F) := by
  refine ⟨?_,?_⟩
  · intro x
    apply S.join.injective
    rw [multiplication_intertwines,hl.1,map_zero]
  · intro x y z
    apply S.join.injective
    simp only [multiplication_intertwines, map_add]
    exact hl.2 _ _ _

theorem actualMixedForms_assoc (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p) (ha : AssociativeLaw p) :
    (S.actualMixedForms h h4).AssociativeCore := by
  intro x y z
  let M := S.actualMixedForms h h4
  have H := S.actualProduct_assoc h h4 ha (x,0,0) (y,0,0) (z,0,0)
  rw [M.productWith_leftTriple,M.productWith_rightTriple] at H
  exact congrArg (fun w : S.outer×S.middle×S.Central=>w.2.2) H

theorem actualMixedForms_lie (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p) (hl : LieLaw p) :
    (S.actualMixedForms h h4).LieCore ∧ (∀ x,S.F x x=0) := by
  let M := S.actualMixedForms h h4
  have H := S.actualProduct_lie h h4 hl
  have hAlt (x : S.outer) := H.1 (x,0,0)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    exact congrArg (fun w : S.outer×S.middle×S.Central=>w.2.1) (hAlt x)
  · intro x w
    have ha := H.antisymmetric (x,0,0) (0,w,0)
    have hb := congrArg (fun z : S.outer×S.middle×S.Central=>z.2.2) ha
    change S.F x (0:S.outer) + M.left x w + M.right 0 0 =
      -(S.F 0 x + M.left 0 0 + M.right w x) at hb
    simpa using hb
  · intro x y z
    have ha := H.2 (x,0,0) (y,0,0) (z,0,0)
    rw [M.productWith_rightTriple,M.productWith_leftTriple,M.productWith_rightTriple] at ha
    exact congrArg (fun w : S.outer×S.middle×S.Central=>w.2.2) ha
  · intro x
    have hx := congrArg (fun w : S.outer×S.middle×S.Central=>w.2.2) (hAlt x)
    change S.F x x + M.left x 0 + M.right 0 x = 0 at hx
    simpa using hx

end LayerSplit
end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.LayerSplit.actualMixedForms_lie


@[expose] public section
namespace InvariantsUniversality.ActiveMiddle
open Module
open scoped Classical
noncomputable section

section MapThird
variable {K X Y : Type u} [Field K] [AddCommGroup X] [Module K X]
variable [AddCommGroup Y] [Module K Y]

theorem thirdPower_map_of_intertwines (q : X→ₗ[K]X→ₗ[K]X) (p : Y→ₗ[K]Y→ₗ[K]Y)
    (e : X≃ₗ[K]Y) (he : ∀ x y,e (q x y)=p (e x) (e y)) :
    Submodule.map e.toLinearMap (thirdPower q) = thirdPower p := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ (⟨⟨x,y,z⟩,rfl⟩|⟨⟨x,y,z⟩,rfl⟩)
    · change e (q (q x y) z)∈thirdPower p
      rw [he,he]
      exact Submodule.subset_span (Or.inl ⟨(e x,e y,e z),rfl⟩)
    · change e (q x (q y z))∈thirdPower p
      rw [he,he]
      exact Submodule.subset_span (Or.inr ⟨(e x,e y,e z),rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ (⟨⟨x,y,z⟩,rfl⟩|⟨⟨x,y,z⟩,rfl⟩)
    · obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      obtain ⟨z,rfl⟩ := e.surjective z
      refine Submodule.mem_map.mpr ⟨q (q x y) z,Submodule.subset_span (Or.inl ⟨(x,y,z),rfl⟩),?_⟩
      change e (q (q x y) z)=_
      rw [he,he]
    · obtain ⟨x,rfl⟩ := e.surjective x
      obtain ⟨y,rfl⟩ := e.surjective y
      obtain ⟨z,rfl⟩ := e.surjective z
      refine Submodule.mem_map.mpr ⟨q x (q y z),Submodule.subset_span (Or.inr ⟨(x,y,z),rfl⟩),?_⟩
      change e (q x (q y z))=_
      rw [he,he]

end MapThird

variable {K A : Type u} [Field K] [AddCommGroup A] [Module K A]
variable {p : A→ₗ[K]A→ₗ[K]A}

namespace LayerSplit
variable (S : LayerSplit p) (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p)

theorem inD_injective : Function.Injective S.inD :=
  Subtype.val_injective.comp Subtype.val_injective

theorem thirdOutput_eq_actual :
    Submodule.map S.inD (S.actualMixedForms h h4).thirdOutput = thirdPower p := by
  let M := S.actualMixedForms h h4
  have hc : S.join.toLinearMap.comp M.putD = S.inD := by
    ext d
    change S.join (0,0,d) = S.inD d
    simp [S.join_apply]
  have ht := thirdPower_map_of_intertwines (M.productWith S.F) p S.join
    (S.multiplication_intertwines h h4)
  rw [M.productWith_exact_third,←Submodule.map_comp,hc] at ht
  exact ht

def thirdOutputEquivActual : (S.actualMixedForms h h4).thirdOutput ≃ₗ[K] thirdPower p :=
  Submodule.equivMapOfInjective S.inD S.inD_injective _ ≪≫ₗ
    LinearEquiv.ofEq _ _ (S.thirdOutput_eq_actual h h4)

structure CheckedCore where
  cut : (S.actualMixedForms h h4).NullCut
  finiteCore : FiniteDimensional K ((S.outer ⧸ cut.kernel)×S.middle×(S.actualMixedForms h h4).thirdOutput)
  exactThird : Submodule.map S.inD (S.actualMixedForms h h4).thirdOutput = thirdPower p
  finiteThird : FiniteDimensional K (thirdPower p)
  thirdBound : finrank K (thirdPower p) ≤ 2*(finrank K (square p ⧸ centralSquare p))^2
  coreAssociative : AssociativeLaw p → AssociativeLaw (K:=K) (A:=((S.outer ⧸ cut.kernel)×S.middle×(S.actualMixedForms h h4).thirdOutput)) (cut.quotientForms.productWith 0)
  coreLie : LieLaw p → LieLaw (K:=K) (A:=((S.outer ⧸ cut.kernel)×S.middle×(S.actualMixedForms h h4).thirdOutput)) (cut.quotientForms.productWith 0)
  coreFourth : FourthZero (K:=K) (A:=((S.outer ⧸ cut.kernel)×S.middle×(S.actualMixedForms h h4).thirdOutput)) (cut.quotientForms.productWith 0)
  actualCentralAlternating : LieLaw p → ∀ x,S.F x x=0
  anyCentralAssociative : AssociativeLaw p → ∀ F,AssociativeLaw ((S.actualMixedForms h h4).productWith F)
  anyCentralLie : LieLaw p → ∀ F,(∀ x,F x x=0) → LieLaw ((S.actualMixedForms h h4).productWith F)
  anyCentralFourth : ∀ F,FourthZero ((S.actualMixedForms h h4).productWith F)

theorem printed_active_middle_core_for_split [FiniteDimensional K (square p ⧸ centralSquare p)] :
    Nonempty (S.CheckedCore h h4) := by
  let M := S.actualMixedForms h h4
  have hM : M.AssociativeCore ∨ M.LieCore :=
    h.elim (fun ha=>Or.inl (S.actualMixedForms_assoc h h4 ha)) (fun hl=>Or.inr (S.actualMixedForms_lie h h4 hl).1)
  let _ : FiniteDimensional K S.middle :=
    FiniteDimensional.of_injective S.middleEquivQuotient.symm.toLinearMap S.middleEquivQuotient.symm.injective
  obtain ⟨C⟩ := M.finite_nullCut hM
  let _ : FiniteDimensional K (S.actualMixedForms h h4).thirdOutput := (M.thirdOutput_finite_bound hM).1
  let _ : FiniteDimensional K (S.outer ⧸ C.kernel) := C.finite
  let E := S.thirdOutputEquivActual h h4
  refine ⟨{ cut := C, finiteCore := inferInstance
            exactThird := S.thirdOutput_eq_actual h h4
            finiteThird := FiniteDimensional.of_injective (V₂:=(S.actualMixedForms h h4).thirdOutput)
              E.symm.toLinearMap E.symm.injective
            thirdBound := ?_
            coreAssociative := fun ha=>C.quotientForms.productWith_associative _
              (C.quotientForms_assoc (S.actualMixedForms_assoc h h4 ha))
            coreLie := fun hl=>C.quotientForms.productWith_lie _
              (C.quotientForms_lie (S.actualMixedForms_lie h h4 hl).1) (fun _=>rfl)
            coreFourth := C.quotientForms.productWith_fourth 0
            actualCentralAlternating := fun hl=>(S.actualMixedForms_lie h h4 hl).2
            anyCentralAssociative := fun ha F=>M.productWith_associative F (S.actualMixedForms_assoc h h4 ha)
            anyCentralLie := fun hl F hF=>M.productWith_lie F (S.actualMixedForms_lie h h4 hl).1 hF
            anyCentralFourth := fun F=>M.productWith_fourth F }⟩
  rw [← E.finrank_eq,S.middleEquivQuotient.finrank_eq]
  exact (M.thirdOutput_finite_bound hM).2

end LayerSplit

theorem printed_active_middle_core_exact (p : A→ₗ[K]A→ₗ[K]A)
    (h : AssociativeLaw p ∨ LieLaw p) (h4 : FourthZero p)
    [FiniteDimensional K (square p ⧸ centralSquare p)] :
    ∃ S : LayerSplit p,Nonempty (S.CheckedCore h h4) := by
  obtain ⟨S⟩ := layerSplit_exists p
  exact ⟨S,S.printed_active_middle_core_for_split h h4⟩

end
end InvariantsUniversality.ActiveMiddle

#print axioms InvariantsUniversality.ActiveMiddle.LayerSplit.thirdOutputEquivActual
#print axioms InvariantsUniversality.ActiveMiddle.LayerSplit.printed_active_middle_core_for_split
#print axioms InvariantsUniversality.ActiveMiddle.printed_active_middle_core_exact
