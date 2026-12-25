import IUPrinted15121ActualFiniteDiagramOldNewNameChart

/-! The exact finite satisfiability step of the original operation diagram.
Every listed equation and disequation is selected from the same Y. Given
primitive reflection, a single assignment in X satisfies them all and
keeps every old X name, including names unused by this finite list. -/

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {X Y Z : Type u}
variable [AlgebraOf σ X] [AlgebraOf σ Y] [AlgebraOf σ Z]

structure SupportedNativeOperationRow (σ : Signature.{v}) {Y : Type u} (S : Finset Y) where
  op : σ.Op
  input : Fin (σ.arity op) → S
  output : S

namespace SupportedNativeOperationRow

variable {S : Finset Y}

def Holds (q : SupportedNativeOperationRow σ S) (t : S → Z) : Prop :=
  AlgebraOf.eval (σ:=σ) q.op (t ∘ q.input) = t q.output

end SupportedNativeOperationRow

namespace NativeFiniteNameChart

variable {f : Hom σ X Y} {S : Finset Y} (C : NativeFiniteNameChart f S)

def namedTerm (y : S) : Term σ (Fin C.oldWidth ⊕ Fin C.newWidth) :=
  .var (C.names.symm y)

def opRow (q : SupportedNativeOperationRow σ S) :
    Term σ (Fin C.oldWidth ⊕ Fin C.newWidth) × Term σ (Fin C.oldWidth ⊕ Fin C.newWidth) :=
  (.app q.op (fun i=>C.namedTerm (q.input i)), C.namedTerm q.output)

def unequalRow (p : S×S) :
    Term σ (Fin C.oldWidth ⊕ Fin C.newWidth) × Term σ (Fin C.oldWidth ⊕ Fin C.newWidth) :=
  (C.namedTerm p.1,C.namedTerm p.2)

def namedActualMatrix (ops : Finset (SupportedNativeOperationRow σ S)) (neq : Finset (S×S)) :
    ActualPrimitiveMatrix σ C.oldWidth C.newWidth := by
  classical
  exact ⟨ops.image C.opRow,neq.image C.unequalRow⟩

def valueAt (a : Fin C.oldWidth→Z) (b : Fin C.newWidth→Z) (y : S) : Z :=
  Sum.elim a b (C.names.symm y)

theorem namedActualMatrix_realize_iff (ops : Finset (SupportedNativeOperationRow σ S))
    (neq : Finset (S×S)) (a : Fin C.oldWidth→Z) (b : Fin C.newWidth→Z) :
    (C.namedActualMatrix ops neq).realizesAt a b ↔
      (∀ q ∈ ops,q.Holds (C.valueAt a b)) ∧
      (∀ p ∈ neq,C.valueAt a b p.1 ≠ C.valueAt a b p.2) := by
  classical
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun q hq => h₁ _ (Finset.mem_image_of_mem C.opRow hq),
      fun p hp => h₂ _ (Finset.mem_image_of_mem C.unequalRow hp)⟩
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro q hq
      change q ∈ ops.image C.opRow at hq
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
      exact h₁ r hr
    · intro q hq
      change q ∈ neq.image C.unequalRow at hq
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
      exact h₂ r hr

theorem assign_valueAt [Nonempty X] (hf : Function.Injective f.toFun)
    (b : Fin C.newWidth→X) (y : S) :
    C.valueAt C.old b y = C.assign b y.val := by
  have h := (C.assign_named hf b (C.names.symm y)).symm
  simpa only [valueAt,Equiv.apply_symm_apply] using h

theorem target_valueAt (y : S) :
    C.valueAt (f.toFun ∘ C.old) C.new y = y.val := by
  have h := C.read_names_in_target (C.names.symm y)
  simpa only [valueAt,Equiv.apply_symm_apply] using h

end NativeFiniteNameChart

/-- Finite atomic/disequality constraints of the larger actual Y can be
realized simultaneously in X. This is an actual assignment, not a
typability or satisfiability callback. The premise is exactly the
already-constructed primitive reflection on the one embedding. -/
theorem actual_finite_named_diagram_patch [Nonempty X]
    (f : Hom σ X Y) (hf : Function.Injective f.toFun)
    (reflect : ∀ n m (φ : ActualPrimitiveMatrix σ n m) (a : Fin n → X),
      φ.originalPrimitiveFormula.Realize (f.toFun ∘ a) → φ.originalPrimitiveFormula.Realize a)
    (S : Finset Y) (ops : Finset (SupportedNativeOperationRow σ S)) (neq : Finset (S×S))
    (hOps : ∀ q ∈ ops,q.Holds (Subtype.val : S→Y))
    (hNeq : ∀ p ∈ neq,p.1 ≠ p.2) :
    ∃ z : Y→X, (∀ x,z (f.toFun x)=x) ∧
      (∀ q ∈ ops,q.Holds (fun y=>z y.val)) ∧
      (∀ p ∈ neq,z p.1.val ≠ z p.2.val) := by
  let C := actualNativeFiniteNameChart f S hf
  let M := C.namedActualMatrix ops neq
  have hR : M.realizesAt (f.toFun ∘ C.old) C.new := by
    apply (C.namedActualMatrix_realize_iff ops neq (f.toFun ∘ C.old) C.new).mpr
    have eq : C.valueAt (f.toFun ∘ C.old) C.new = (Subtype.val : S→Y) :=
      funext C.target_valueAt
    rw [eq]
    exact ⟨hOps,fun p hp eq => hNeq p hp (Subtype.ext eq)⟩
  have hBack : M.originalPrimitiveFormula.Realize C.old :=
    reflect C.oldWidth C.newWidth M C.old
      ((M.originalPrimitiveFormula_realize_iff (f.toFun ∘ C.old)).mpr ⟨C.new,hR⟩)
  obtain ⟨b,hb⟩ := (M.originalPrimitiveFormula_realize_iff C.old).mp hBack
  have hWrites := (C.namedActualMatrix_realize_iff ops neq C.old b).mp hb
  have eq : C.valueAt C.old b = fun y => C.assign b y.val := funext (C.assign_valueAt hf b)
  rw [eq] at hWrites
  exact ⟨C.assign b,C.assign_old hf b,hWrites⟩

end
end InvariantsUniversality.ResidualDetector
