module
public import JointGroupsPairingExact
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.TypeTags.Hom

@[expose] public section
open scoped commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

variable {L R D E : Type u} [AddCommGroup L] [AddCommGroup R] [AddCommGroup D] [AddCommGroup E]

def passiveTensor (T : L →+ R →+ D) : L →+ R →+ D × E where
  toFun x := (T x).prod 0
  map_zero' := by ext y <;> simp [AddMonoidHom.prod_apply]
  map_add' := by intro x z; ext y <;> simp [AddMonoidHom.prod_apply]

def PairingGroup.axes (T : L →+ R →+ D) : PairingGroup T →* Multiplicative (L × R) where
  toFun x := Multiplicative.ofAdd (x.left,x.right)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem PairingGroup.axes_surjective (T : L →+ R →+ D) : Function.Surjective (axes T) :=
  fun p => ⟨⟨p.toAdd.1,p.toAdd.2,0⟩,rfl⟩

theorem PairingGroup.axes_ker (T : L →+ R →+ D) :
    (axes T).ker = (centerEmbedding T).range := by
  ext x
  constructor
  · intro h
    have he : (x.left,x.right) = (0,0) := MonoidHom.mem_ker.mp h
    exact ⟨Multiplicative.ofAdd x.center,extensionality (congrArg Prod.fst he).symm
      (congrArg Prod.snd he).symm rfl⟩
  · rintro ⟨d,rfl⟩
    exact MonoidHom.mem_ker.mpr rfl

theorem PairingGroup.centerEmbedding_central (T : L →+ R →+ D) :
    (centerEmbedding T).range ≤ Subgroup.center (PairingGroup T) := by
  rintro _ ⟨d,rfl⟩
  exact Subgroup.mem_center_iff.mpr (fun a => (center_commutes a d).eq)

def PairingGroup.activeCenter (T : L →+ R →+ D) :
    Multiplicative D →* PairingGroup (passiveTensor (E:=E) T) :=
  (centerEmbedding _).comp (AddMonoidHom.inl D E).toMultiplicative

theorem PairingGroup.activeCenter_injective (T : L →+ R →+ D) :
    Function.Injective (activeCenter (E:=E) T) :=
  fun _ _ h => congrArg (fun p : PairingGroup (passiveTensor (E:=E) T) =>
    Multiplicative.ofAdd p.center.1) h

theorem PairingGroup.commutator_le_active (T : L →+ R →+ D) :
    commutator (PairingGroup (passiveTensor (E:=E) T)) ≤ (activeCenter T).range := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  refine ⟨Multiplicative.ofAdd (T x.left y.right - T y.left x.right),?_⟩
  rw [commutator_coordinates]
  refine extensionality ?_ ?_ ?_
  · rfl
  · rfl
  change (_, (0 : E)) = (_, (0 : E)) - (_, (0 : E))
  simp

theorem PairingGroup.passive_derived_fits (T : L →+ R →+ D) :
    ∃ f : commutator (PairingGroup (passiveTensor (E:=E) T)) →* Multiplicative D, Function.Injective f := by
  let g := activeCenter (E:=E) T
  let e := MulEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ (h : g.rangeRestrict _ = g.rangeRestrict _) => activeCenter_injective T (congrArg Subtype.val h),
      g.rangeRestrict_surjective⟩
  exact ⟨e.symm.toMonoidHom.comp (Subgroup.inclusion (commutator_le_active T)),
    e.symm.injective.comp (Subgroup.inclusion_injective _)⟩

#print axioms PairingGroup.passive_derived_fits
end
end IU.Root.Ch17.JointGroups
