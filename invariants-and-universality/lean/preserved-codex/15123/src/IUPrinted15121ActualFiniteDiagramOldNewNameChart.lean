import IUPrinted15121ActualOriginalQuantifierFreeDNFAndPrimitiveBlock
import Mathlib.Logic.Equiv.Sum

/-! A real finite name chart for the atomic diagram under an existing
original embedding. Names in the image keep their exact old value;
all other finitely inspected names are witness slots. -/

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {X Y : Type u} [AlgebraOf σ X] [AlgebraOf σ Y]
variable (f : Hom σ X Y) (S : Finset Y)

abbrev AtomicOldName := {x : X // f.toFun x ∈ S}
abbrev AtomicNewName := {y : S // y.val ∉ Set.range f.toFun}

def atomic_name_partition_map : AtomicOldName f S ⊕ AtomicNewName f S → S :=
  Sum.elim (fun x => ⟨f.toFun x.val,x.property⟩) Subtype.val

private theorem atomic_name_partition_injective (hf : Function.Injective f.toFun) :
    Function.Injective (atomic_name_partition_map f S) := by
  rintro (a|b) (a'|b') h
  · exact congrArg Sum.inl (Subtype.ext (hf (congrArg (fun z : S => z.val) h)))
  · exact (b'.property ⟨a.val,congrArg (fun z : S => z.val) h⟩).elim
  · exact (b.property ⟨a'.val,(congrArg (fun z : S => z.val) h).symm⟩).elim
  · exact congrArg Sum.inr (Subtype.ext h)

private theorem atomic_name_partition_surjective :
    Function.Surjective (atomic_name_partition_map f S) := by
  classical
  intro y
  by_cases h : y.val ∈ Set.range f.toFun
  · obtain ⟨x,hx⟩ := h
    have hm : f.toFun x ∈ S := hx.symm ▸ y.property
    exact ⟨Sum.inl ⟨x,hm⟩,Subtype.ext hx⟩
  · exact ⟨Sum.inr ⟨y,h⟩,rfl⟩

structure NativeFiniteNameChart where
  oldWidth : ℕ
  newWidth : ℕ
  names : (Fin oldWidth ⊕ Fin newWidth) ≃ S
  old : Fin oldWidth → X
  old_name_eq : ∀ i,(names (.inl i)).val = f.toFun (old i)
  new_not_old : ∀ j,(names (.inr j)).val ∉ Set.range f.toFun

def actualNativeFiniteNameChart (hf : Function.Injective f.toFun) :
    NativeFiniteNameChart f S := by
  let _ : Finite (AtomicOldName f S) := Finite.of_injective
    (fun x : AtomicOldName f S => (⟨f.toFun x.val,x.property⟩ : S))
    (fun x y h => Subtype.ext (hf (congrArg (fun z : S => z.val) h)))
  let _ : Fintype (AtomicOldName f S) := Fintype.ofFinite _
  let _ : Fintype (AtomicNewName f S) := Fintype.ofFinite _
  let eO := Fintype.equivFin (AtomicOldName f S)
  let eN := Fintype.equivFin (AtomicNewName f S)
  let e := Equiv.ofBijective (atomic_name_partition_map f S)
    ⟨atomic_name_partition_injective f S hf,atomic_name_partition_surjective f S⟩
  exact
    { oldWidth := Fintype.card (AtomicOldName f S)
      newWidth := Fintype.card (AtomicNewName f S)
      names := (Equiv.sumCongr eO.symm eN.symm).trans e
      old := fun i => (eO.symm i).val
      old_name_eq := fun _ => rfl
      new_not_old := fun j => (eN.symm j).property }

namespace NativeFiniteNameChart

variable {f S} (C : NativeFiniteNameChart f S)

def new (j : Fin C.newWidth) : Y :=
  (C.names (.inr j)).val

/-- Every old name of the original embedding has its same old value,
including old constants not mentioned in the current finite table. -/
def assign [Nonempty X] (b : Fin C.newWidth→X) (y : Y) : X := by
  classical
  exact if h : y ∈ Set.range f.toFun then Classical.choose h
  else if hs : y ∈ S then Sum.elim C.old b (C.names.symm ⟨y,hs⟩)
  else Classical.choice (inferInstance : Nonempty X)

theorem assign_old [Nonempty X] (hf : Function.Injective f.toFun)
    (b : Fin C.newWidth→X) (x : X) :
    C.assign b (f.toFun x) = x := by
  have h : f.toFun x ∈ Set.range f.toFun := Set.mem_range_self x
  rw [assign,dite_eq_left h]
  exact hf (Classical.choose_spec h)

theorem assign_named [Nonempty X] (hf : Function.Injective f.toFun)
    (b : Fin C.newWidth→X) (i : Fin C.oldWidth ⊕ Fin C.newWidth) :
    C.assign b (C.names i).val = Sum.elim C.old b i := by
  cases i with
  | inl i =>
    rw [C.old_name_eq,C.assign_old hf] <;> rfl
  | inr j =>
    have h : (C.names (.inr j)).val ∉ Set.range f.toFun := C.new_not_old j
    have hs : (C.names (.inr j)).val ∈ S := (C.names (.inr j)).property
    have e : C.names.symm ⟨(C.names (.inr j)).val,hs⟩ = .inr j :=
      C.names.symm_apply_apply (.inr j)
    rw [assign,dite_eq_right h,dite_eq_left hs,e]

theorem read_names_in_target (i : Fin C.oldWidth ⊕ Fin C.newWidth) :
    Sum.elim (f.toFun ∘ C.old) C.new i = (C.names i).val := by
  cases i with
  | inl i => exact (C.old_name_eq i).symm
  | inr _ => rfl

end NativeFiniteNameChart

end
end InvariantsUniversality.ResidualDetector
