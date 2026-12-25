import IUPrinted15121ActualFiniteNamedDiagramPatchFromPrimitiveReflection

/-! Exact expanded-language atomic diagram of the same original algebra.
New constant names are a distinct sum tag from original nullary operators. -/

open FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v w
noncomputable section

variable {σ : Signature.{v}} {Y : Type u} [AlgebraOf σ Y]

abbrev ActualOriginalOpApplication (σ : Signature.{v}) (Y : Type u) :=
  Σ o : σ.Op, Fin (σ.arity o) → Y

abbrev ActualOriginalDistinctNames (Y : Type u) := {p : Y×Y // p.1≠p.2}

def actualOriginalNamedTerm (σ : Signature.{v}) {Y : Type u} (y : Y) :
    (σ.actualFirstOrderLanguage[[Y]]).Term Empty :=
  (σ.actualFirstOrderLanguage.con y).term

def actualOriginalOperationDiagramSentence (q : ActualOriginalOpApplication σ Y) :
    (σ.actualFirstOrderLanguage[[Y]]).Sentence :=
  (FirstOrder.Language.Term.func
    (Sum.inl ⟨q.1,rfl⟩ : (σ.actualFirstOrderLanguage[[Y]]).Functions (σ.arity q.1))
    (fun i => actualOriginalNamedTerm σ (q.2 i))).equal
      (actualOriginalNamedTerm σ (AlgebraOf.eval (σ:=σ) q.1 q.2))

def actualOriginalDistinctDiagramSentence (σ : Signature.{v}) (q : ActualOriginalDistinctNames Y) :
    (σ.actualFirstOrderLanguage[[Y]]).Sentence :=
  ((actualOriginalNamedTerm σ q.val.1).equal (actualOriginalNamedTerm σ q.val.2)).not

variable {Z : Type w} [(σ.actualFirstOrderLanguage).Structure Z]
variable [(σ.actualFirstOrderLanguage[[Y]]).Structure Z]
variable [(σ.actualFirstOrderLanguage.lhomWithConstants Y).IsExpansionOn Z]

def actualOriginalNamedValue (σ : Signature.{v}) {Y : Type u} {Z : Type w}
    [(σ.actualFirstOrderLanguage[[Y]]).Structure Z] (y : Y) : Z :=
  σ.actualFirstOrderLanguage.con y

theorem actualOriginalOperationDiagramSentence_read (q : ActualOriginalOpApplication σ Y) :
    Z ⊨ actualOriginalOperationDiagramSentence q ↔
      FirstOrder.Language.Structure.funMap (L:=σ.actualFirstOrderLanguage) ⟨q.1,rfl⟩
        (fun i => actualOriginalNamedValue σ (Z:=Z) (q.2 i)) =
        actualOriginalNamedValue σ (Z:=Z) (AlgebraOf.eval (σ:=σ) q.1 q.2) := by
  change FirstOrder.Language.Formula.Realize (actualOriginalOperationDiagramSentence q)
    (default : Empty→Z) ↔ _
  erw [actualOriginalOperationDiagramSentence,FirstOrder.Language.Formula.realize_equal,
    FirstOrder.Language.Term.realize_func, FirstOrder.Language.withConstants_funMap_sumInl]
  simp only [actualOriginalNamedTerm,FirstOrder.Language.Term.realize_constants] <;> rfl

theorem actualOriginalDistinctDiagramSentence_read (q : ActualOriginalDistinctNames Y) :
    Z ⊨ actualOriginalDistinctDiagramSentence σ q ↔
      actualOriginalNamedValue σ (Z:=Z) q.val.1 ≠ actualOriginalNamedValue σ (Z:=Z) q.val.2 := by
  change FirstOrder.Language.Formula.Realize (actualOriginalDistinctDiagramSentence σ q)
    (default : Empty→Z) ↔ _
  simp only [actualOriginalDistinctDiagramSentence,FirstOrder.Language.Formula.realize_not,
    FirstOrder.Language.Formula.realize_equal,actualOriginalNamedTerm,
    FirstOrder.Language.Term.realize_constants] <;> rfl

end
end InvariantsUniversality.ResidualDetector
