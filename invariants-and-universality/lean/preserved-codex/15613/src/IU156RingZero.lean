module
public import IU156RingStages
public import IU156Sharp

/-! Theorem 15.6.1, p. 298, integral rings with zero unary modulus. The
product of the two sequence quotients is the host, with multiplication
landing in the second coordinate. -/
@[expose] public section
open scoped Cardinal
open IU.Root.Packing
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
noncomputable section

def RingLaw (E : Set (RingWord × RingWord)) : Prop :=
  ∀ (A : Type u) [NonUnitalRing A], RingModels E A → ∀ x y z : A, x * y * z = 0

def RingHost (c : Cardinal.{u}) (E : Set (RingWord × RingWord)) : Prop :=
  ∃ (B : Type u) (_ : NonUnitalRing B), Cardinal.mk B ≤ c ∧ RingModels E B ∧
    ∀ (A : Type u) [NonUnitalRing A], Cardinal.mk A ≤ c → RingModels E A →
      ∃ e : A →+ B, Function.Injective e ∧ ∀ x y, e (x * y) = e x * e y

namespace Integral
variable {c : Cardinal.{u}} {E : Set (RingWord × RingWord)}

@[instance_reducible] def splitRing {P D : Type u} [AddCommGroup P] [AddCommGroup D] (F : P →+ P →+ D) :
    NonUnitalRing (P × D) where
  mul x y := (0,F x.1 y.1)
  zero_mul y := Prod.ext rfl (show F 0 y.1 = 0 by rw [map_zero]; rfl)
  mul_zero x := Prod.ext rfl (map_zero _)
  mul_assoc x y z := Prod.ext rfl (show F 0 z.1 = F x.1 0 by rw [map_zero,map_zero]; rfl)
  left_distrib x y z := Prod.ext (zero_add _).symm (map_add (F x.1) y.1 z.1)
  right_distrib x y z := Prod.ext (zero_add _).symm
    (show F (x.1 + y.1) z.1 = F x.1 z.1 + F y.1 z.1 by rw [map_add]; rfl)

theorem zero_host (hc : ℵ₀ ≤ c) (h : RingLaw.{u} E) (ha : HypothesisA c)
    (hm : modulus E = 0) : RingHost c E := by
  have hD := (smallDivisible_card hc).le
  obtain ⟨T,hT⟩ := common_table E hD ha.2
  let P := SequenceQuotient (Axis c)
  let D := SequenceQuotient (SmallDivisible c)
  let F := seqTable T
  let : NonUnitalRing (P × D) := splitRing F
  refine ⟨P × D,inferInstance,
    slot_card_pair hc ((sequenceQuotient_card (axis_card hc)).trans_eq ha.1)
      ((sequenceQuotient_card hD).trans_eq ha.1),?_,?_⟩
  · have h3 (x y z : P × D) : x * y * z = 0 := by
      refine Prod.ext rfl ?_
      change F 0 z.1 = 0
      rw [map_zero]
      rfl
    obtain ⟨hp,hu⟩ := seq_tests hT.1
    apply (integral_tests h3).mpr
    constructor
    · intro p h x
      rw [unary_zero hm h,zero_smul]
      exact Prod.ext (smul_zero _).symm (hu p h x.1).symm
    · intro p h x y
      exact Prod.ext (show p.1 • (0 : P) + p.2 • (0 : P) = 0 by simp)
        (hp p h x.1 y.1)
  · intro A _ hsize hA
    obtain ⟨g,B,hg,hmul,hp,hu⟩ := zero_normalization hm hA (h A hA) hsize
    obtain ⟨l,hl,hr⟩ := seq_receives hc hT (V_card hsize) B ⟨hp,hu⟩
    let j := sequenceDiagonal (SmallDivisible c)
    let e := (l.comp (π A)).prod (j.comp g)
    refine ⟨e,?_,fun x y => ?_⟩
    · intro x y hxy
      exact hg (Prod.ext (hl (congrArg Prod.fst hxy))
        (sequenceDiagonal_injective _ (congrArg Prod.snd hxy)))
    · apply Prod.ext
      · change l (π A (x*y)) = 0
        rw [(hmul x y).1,map_zero]
      · change sequenceDiagonal _ (g (x*y)) = seqTable T (l (π A x)) (l (π A y))
        rw [hr,(hmul x y).2]

#print axioms zero_host
end Integral
end
end IU.Root.Ch17.JointGroups.Boundary
