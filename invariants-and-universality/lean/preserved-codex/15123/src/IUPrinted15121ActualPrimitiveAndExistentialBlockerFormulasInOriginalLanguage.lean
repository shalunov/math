import IUPrinted15121ActualOriginalExistentialGraphBlockerExcludesFailedPrimitive
import Mathlib.ModelTheory.Complexity

open FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v w
noncomputable section

variable {σ : Signature.{v}}

namespace Term

def actualFirstOrderTerm {V : Type w} (t : Term σ V) : σ.actualFirstOrderLanguage.Term V :=
  match t with
  | .var i => .var i
  | .app o args => .func ⟨o,rfl⟩ (fun i => actualFirstOrderTerm (args i))

theorem actualFirstOrderTerm_realize {V : Type w} {A : Type u} [AlgebraOf σ A]
    (t : Term σ V) (a : V → A) : t.actualFirstOrderTerm.realize a = t.eval a := by
  induction t with
  | var i => rfl
  | app o args ih =>
    exact congrArg (AlgebraOf.eval (σ := σ) (A := A) o) (funext ih)

end Term

namespace ActualPrimitiveMatrix

variable {n m : ℕ} {A H : Type u} [AlgebraOf σ A] [AlgebraOf σ H]

def matrixFormula (φ : ActualPrimitiveMatrix σ n m) :
    σ.actualFirstOrderLanguage.Formula (Fin n ⊕ Fin m) :=
  (Language.Formula.iInf fun q : φ.positive => q.val.1.actualFirstOrderTerm.equal q.val.2.actualFirstOrderTerm) ⊓
    (Language.Formula.iInf fun q : φ.negative => (q.val.1.actualFirstOrderTerm.equal q.val.2.actualFirstOrderTerm).not)

def originalPrimitiveFormula (φ : ActualPrimitiveMatrix σ n m) : σ.actualFirstOrderLanguage.Formula (Fin n) :=
  Language.Formula.iExs (Fin m) φ.matrixFormula

theorem originalPrimitiveFormula_realize_iff (φ : ActualPrimitiveMatrix σ n m) (a : Fin n → A) :
    φ.originalPrimitiveFormula.Realize a ↔ ∃ b : Fin m → A, φ.realizesAt a b := by
  rw [originalPrimitiveFormula,Language.Formula.realize_iExs]
  refine exists_congr (fun b => ?_)
  rw [matrixFormula,Language.Formula.realize_inf,Language.Formula.realize_iInf,Language.Formula.realize_iInf]
  simp only [Language.Formula.realize_equal,Language.Formula.realize_not,Term.actualFirstOrderTerm_realize]
  exact and_congr
    ⟨fun h q hq => h ⟨q,hq⟩,fun h q => h q.val q.property⟩
    ⟨fun h q hq => h ⟨q,hq⟩,fun h q => h q.val q.property⟩

theorem actualPrimitiveFormula_preserved_by_hom (φ : ActualPrimitiveMatrix σ n m)
    (f : Hom σ A H) (hf : Function.Injective f.toFun) (a : Fin n → A)
    (h : φ.originalPrimitiveFormula.Realize a) :
    φ.originalPrimitiveFormula.Realize (f.toFun ∘ a) := by
  obtain ⟨b,hp,hn⟩ := (φ.originalPrimitiveFormula_realize_iff a).1 h
  have hRead (t : Term σ (Fin n ⊕ Fin m)) :
      f.toFun (t.eval (Sum.elim a b)) = t.eval (Sum.elim (f.toFun ∘ a) (f.toFun ∘ b)) :=
    (Term.eval_hom f t (Sum.elim a b)).trans
      (congrArg (fun q : Fin n ⊕ Fin m → H => t.eval q) (funext (fun i => by cases i <;> rfl)))
  apply (φ.originalPrimitiveFormula_realize_iff _).2
  refine ⟨f.toFun ∘ b,fun q hq => ?_,fun q hq eq => ?_⟩
  · exact (hRead q.1).symm.trans ((congrArg f.toFun (hp q hq)).trans (hRead q.2))
  · exact hn q hq (hf ((hRead q.1).trans (eq.trans (hRead q.2).symm)))

namespace GraphBlocker

def linksFormula (k : GraphBlocker.{u,v} σ n) :
    σ.actualFirstOrderLanguage.Formula (Fin n ⊕ k.Vars) :=
  Language.Formula.iInf fun i : Fin n => (FirstOrder.Language.Term.var (.inr (k.link i))).equal (.var (.inl i))

def graphFormula (k : GraphBlocker.{u,v} σ n) :
    σ.actualFirstOrderLanguage.Formula (Fin n ⊕ k.Vars) :=
  Language.Formula.iInf fun j : k.Premises =>
    let q := k.atom j
    let t : σ.actualFirstOrderLanguage.Term (Fin n ⊕ k.Vars) :=
      FirstOrder.Language.Term.func ⟨q.op,rfl⟩ (fun i => .var (.inr (q.input i)))
    (FirstOrder.Language.Term.var (.inr q.output)).equal t

def negativeFormula (k : GraphBlocker.{u,v} σ n) :
    σ.actualFirstOrderLanguage.Formula (Fin n ⊕ k.Vars) :=
  match k.separates with
  | none => ⊤
  | some p => ((FirstOrder.Language.Term.var (.inr p.1)).equal (.var (.inr p.2))).not

def originalExistentialFormula (k : GraphBlocker.{u,v} σ n) :
    σ.actualFirstOrderLanguage.Formula (Fin n) :=
  Language.Formula.iExs k.Vars (k.linksFormula ⊓ (k.graphFormula ⊓ k.negativeFormula))

theorem originalExistentialFormula_realize_iff (k : GraphBlocker.{u,v} σ n) (a : Fin n → A) :
    k.originalExistentialFormula.Realize a ↔ k.Realizes a := by
  rw [originalExistentialFormula,Language.Formula.realize_iExs]
  refine exists_congr (fun b => ?_)
  simp only [Language.Formula.realize_inf,linksFormula,graphFormula,Language.Formula.realize_iInf,Language.Formula.realize_equal]
  have hNeg : k.negativeFormula.Realize (Sum.elim a b) ↔
      match k.separates with
      | none => True
      | some p => b p.1 ≠ b p.2 := by
    cases h : k.separates <;> simp only [negativeFormula,h,Language.Formula.realize_top,Language.Formula.realize_not,
      Language.Formula.realize_equal,FirstOrder.Language.Term.realize_var,Sum.elim_inr]
  exact and_congr_right (fun _ => and_congr_right (fun _ => hNeg))

theorem originalExistentialFormula_preserved_by_hom (k : GraphBlocker.{u,v} σ n)
    (f : Hom σ A H) (hf : Function.Injective f.toFun) (a : Fin n → A)
    (h : k.originalExistentialFormula.Realize a) :
    k.originalExistentialFormula.Realize (f.toFun ∘ a) := by
  obtain ⟨b,hLinks,hGraph,hNeg⟩ := (k.originalExistentialFormula_realize_iff a).1 h
  apply (k.originalExistentialFormula_realize_iff _).2
  refine ⟨f.toFun ∘ b,fun i => congrArg f.toFun (hLinks i),fun j => ?_,?_⟩
  · exact (congrArg f.toFun (hGraph j)).trans (f.preserves (k.atom j).op (b ∘ (k.atom j).input))
  · cases h : k.separates with
    | none => trivial
    | some p =>
      have hNe : b p.1 ≠ b p.2 := by simpa only [h] using hNeg
      exact fun ne => hNe (hf ne)

end GraphBlocker

/-- The genuine original-language separator: it is an existential
graph formula, true in the same G and incompatible with the specific
primitive request in the entire residual class. -/
theorem actual_original_language_primitive_blocker [Finite A] [Nonempty A]
    (φ : ActualPrimitiveMatrix σ n m) (a : Fin n → H)
    (h : ¬ φ.CanRealizeInResidualExtension (A := A) a) :
    ∃ k : GraphBlocker.{u,v} σ n, k.originalExistentialFormula.Realize a ∧
      ∀ (D : Type u) [AlgebraOf σ D], IsResidualOf σ A D → ∀ x : Fin n → D,
        k.originalExistentialFormula.Realize x → ¬ φ.originalPrimitiveFormula.Realize x := by
  obtain ⟨k,hr,hb⟩ := φ.actual_existential_graph_blocker_of_failed_extension a h
  exact ⟨k,(k.originalExistentialFormula_realize_iff a).2 hr,fun D _ hD x hk hφ =>
    hb D hD x ((k.originalExistentialFormula_realize_iff x).1 hk)
      ((φ.originalPrimitiveFormula_realize_iff x).1 hφ)⟩

end ActualPrimitiveMatrix
end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.ActualPrimitiveMatrix.actual_original_language_primitive_blocker
