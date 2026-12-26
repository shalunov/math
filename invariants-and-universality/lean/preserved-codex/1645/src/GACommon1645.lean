import GAStalk1645
import Mathlib.Algebra.Group.Pi.Lemmas

/-! A common ordinary group containing all stalks. The class-two
identities, including a bound on the exponent of the derived subgroup,
are stable under arbitrary products. The small-derived classes need
their own joint embedding theorem. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632
open scoped Classical commutatorElement
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {a : Cardinal.{u}}

theorem SectionMap.comp {G : GroupName B a} {U : Ultra B}
    {X Y : Type u} [Group X] [Group Y] {f : Val B a → X}
    (hf : SectionMap U G f) (e : X →* Y) (he : Function.Injective e) :
    SectionMap U G (e ∘ f) where
  unit := (congrArg e hf.unit).trans (map_one e)
  eq x y hx hy := (hf.eq x y hx hy).trans he.eq_iff.symm
  mul x y hx hy := (congrArg e (hf.mul x y hx hy)).trans (map_mul e _ _)

namespace Common
variable (Y : I → Type u) [∀ i, Group (Y i)]

theorem piTwo (h : ∀ i, GroundTwo (Y i)) : GroundTwo (∀ i, Y i) := by
  intro x y z
  funext i
  exact h i (x i) (y i) (z i)

theorem piDerived (x : ∀ i, Y i) (hx : x ∈ commutator (∀ i, Y i)) (i : I) :
    x i ∈ commutator (Y i) := by
  let f := Pi.evalMonoidHom Y i
  have hf : Function.Surjective f := fun y => ⟨Pi.mulSingle i y, Pi.mulSingle_eq_same i y⟩
  rw [← map_commutator_of_surjective hf]
  exact Subgroup.mem_map_of_mem f hx

def Joint (L : Law) : Prop :=
  ∃ (X : Type u) (_inst : Group X), GroundLaw L X ∧
    ∀ i, ∃ f : Y i →* X, Function.Injective f

theorem piJoint {L : Law} (hp : GroundLaw L (∀ i, Y i)) : Joint Y L :=
  ⟨(∀ i, Y i), inferInstance, hp, fun i =>
    ⟨MonoidHom.mulSingle Y i, Pi.mulSingle_injective (M := Y) i⟩⟩

theorem jointOfSmall
    (hs : ∀ b, (∀ i, GroundLaw (.small b) (Y i)) → Joint Y (.small b))
    (L : Law) (h : ∀ i, GroundLaw L (Y i)) : Joint Y L := by
  cases L with
  | two => exact piJoint Y (piTwo Y h)
  | exponent n hn =>
    refine piJoint Y ⟨piTwo Y (fun i => (h i).1), ?_⟩
    intro x
    funext i
    exact (h i).2 (x i)
  | derived n hn =>
    refine piJoint Y ⟨piTwo Y (fun i => (h i).1), ?_⟩
    intro x hx
    funext i
    exact (h i).2 (x i) (piDerived Y x hx i)
  | small b => exact hs b h
end Common

theorem groupAmbientOfSmall
    (hs : ∀ {J : Type u} (Y : J → Type u) [∀ i, Group (Y i)] (b : Bool),
      (∀ i, GroundLaw (.small b) (Y i)) → Common.Joint Y (.small b))
    (a : Cardinal.{u}) (L : Law) : Nonempty (GroupAmbient B a L) := by
  let J := {G : GroupName B a // L.holds ⊤ G} × Ultra B
  let Y (j : J) := Stalk j.1.property.1 j.2
  let : ∀ j, Group (Y j) := fun j => Stalk.group j.1.property.1 j.2
  have h (j : J) : GroundLaw L (Y j) := Stalk.groundLaw j.2 j.1.property
  obtain ⟨X,g,hX,fit⟩ := Common.jointOfSmall Y (hs Y) L h
  refine ⟨⟨X,hX,?_⟩⟩
  intro G hg U
  obtain ⟨f,hf⟩ := fit (⟨G,hg⟩,U)
  exact ⟨_,(Stalk.sectionMap hg.1 U).comp f hf⟩

end IU1645
end

#print axioms IU1645.Common.piDerived
#print axioms IU1645.groupAmbientOfSmall
