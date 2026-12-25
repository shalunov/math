import IUPrinted15123ActualIndependentMaximalProfilesOrdinaryCardinalSum
import IUPrinted15121ActualFinitaryAlgebraFirstOrderLanguageAndStoneTermRead
import Mathlib.ModelTheory.Complexity
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma

/-!
Finite existential diagrams and exact maximal-profile persistence for the
printed possibly incomplete companion. This does not prove Burris existence.
The language below has exactly the original operations, including arity zero.
-/
namespace InvariantsUniversality.ResidualDetector.MixedProfiles

universe u v w
noncomputable section

open FirstOrder

variable {σ : Signature.{v}}
variable {X Y : Type u} [AlgebraOf σ X] [AlgebraOf σ Y]

/-- This is an embedding of the real operation structure, not of a reduct
with the constant symbols removed. -/
def asProfileLanguageEmbedding (f : Hom σ X Y) (hf : Function.Injective f.toFun) :
    σ.actualFirstOrderLanguage.Embedding X Y where
  toFun := f.toFun
  inj' := hf
  map_fun' := by
    intro n o x
    exact f.preserves o.val (fun i => x (Fin.cast o.property i))
  map_rel' := fun r => r.elim

private theorem diagramFold_isQF {L : FirstOrder.Language.{v,0}} {α : Type w} {n : ℕ}
    (l : List (L.BoundedFormula α n)) (h : ∀ p ∈ l, p.IsQF) :
    (l.foldr (· ⊓ ·) ⊤).IsQF := by
  induction l with
  | nil => exact FirstOrder.Language.BoundedFormula.IsQF.top
  | cons p l ih =>
    exact (h p (by simp)).inf (ih (fun q hq => h q (by simp [hq])))

theorem diagramInf_isQF {L : FirstOrder.Language.{v,0}} {α : Type w} {D : Type*} [Finite D]
    {n : ℕ} (φ : D → L.BoundedFormula α n) (h : ∀ d, (φ d).IsQF) :
    (FirstOrder.Language.BoundedFormula.iInf φ).IsQF := by
  unfold FirstOrder.Language.BoundedFormula.iInf
  apply diagramFold_isQF
  intro p hp
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hp
  exact h d

theorem diagramExs_isExistential {L : FirstOrder.Language.{v,0}} {α : Type w} {n : ℕ}
    (φ : L.BoundedFormula α n) (h : φ.IsExistential) :
    φ.exs.IsExistential := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih φ.ex (.ex h)

variable (P : Type u) [AlgebraOf σ P]

abbrev OperatorTuple := Σ o : σ.Op, Fin (σ.arity o) → P
abbrev UnequalPair := {p : P × P // p.1 ≠ p.2}

def profileDiagramVariable {n : ℕ} (e : P ≃ Fin n) (x : P) :
    σ.actualFirstOrderLanguage.Term (Empty ⊕ Fin n) :=
  .var (.inr (e x))

def profileDiagramEquation {n : ℕ} (e : P ≃ Fin n) (q : OperatorTuple (σ:=σ) P) :
    σ.actualFirstOrderLanguage.BoundedFormula Empty n :=
  (FirstOrder.Language.Term.func (L:=σ.actualFirstOrderLanguage) (l:=σ.arity q.1) ⟨q.1,rfl⟩
    (fun j => profileDiagramVariable (σ:=σ) P e (q.2 j))).bdEqual
      (profileDiagramVariable (σ:=σ) P e (AlgebraOf.eval (σ:=σ) q.1 q.2))

def profileDiagramDisequation {n : ℕ} (e : P ≃ Fin n) (q : UnequalPair P) :
    σ.actualFirstOrderLanguage.BoundedFormula Empty n :=
  ((profileDiagramVariable (σ:=σ) P e q.val.1).bdEqual
    (profileDiagramVariable (σ:=σ) P e q.val.2)).not

variable [Finite P] [Finite σ.Op]

def profileDiagramMatrix {n : ℕ} (e : P ≃ Fin n) :
    σ.actualFirstOrderLanguage.BoundedFormula Empty n :=
  FirstOrder.Language.BoundedFormula.iInf (profileDiagramEquation (σ:=σ) P e) ⊓
    FirstOrder.Language.BoundedFormula.iInf (profileDiagramDisequation (σ:=σ) P e)

theorem profileDiagramMatrix_isQF {n : ℕ} (e : P ≃ Fin n) :
    (profileDiagramMatrix (σ:=σ) P e).IsQF := by
  unfold profileDiagramMatrix
  apply FirstOrder.Language.BoundedFormula.IsQF.inf
  · apply diagramInf_isQF
    intro q
    exact (FirstOrder.Language.BoundedFormula.IsAtomic.equal _ _).isQF
  · apply diagramInf_isQF
    intro q
    exact (FirstOrder.Language.BoundedFormula.IsAtomic.equal _ _).isQF.not

def profileDiagramSentence {n : ℕ} (e : P ≃ Fin n) : σ.actualFirstOrderLanguage.Sentence :=
  (profileDiagramMatrix (σ:=σ) P e).exs

theorem profileDiagramSentence_isExistential {n : ℕ} (e : P ≃ Fin n) :
    (profileDiagramSentence (σ:=σ) P e).IsExistential :=
  diagramExs_isExistential _ (profileDiagramMatrix_isQF (σ:=σ) P e).isExistential

theorem profileDiagramSentence_iff_embedding {n : ℕ} (e : P ≃ Fin n)
    (Z : Type u) [AlgebraOf σ Z] :
    FirstOrder.Language.Sentence.Realize Z (profileDiagramSentence (σ:=σ) P e) ↔
      ∃ f : Hom σ P Z, Function.Injective f.toFun := by
  change FirstOrder.Language.Formula.Realize (profileDiagramMatrix (σ:=σ) P e).exs
    (default : Empty → Z) ↔ _
  rw [FirstOrder.Language.BoundedFormula.realize_exs]
  simp only [profileDiagramMatrix, FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_iInf]
  constructor
  · rintro ⟨a,hop,hsep⟩
    let f : Hom σ P Z :=
      { toFun := a ∘ e
        preserves := by
          intro o x
          exact Eq.symm (hop ⟨o,x⟩) }
    refine ⟨f,?_⟩
    intro x y hxy
    by_contra h
    exact (hsep ⟨(x,y),h⟩) hxy
  · rintro ⟨f,hf⟩
    refine ⟨f.toFun ∘ e.symm,?_,?_⟩
    · rintro ⟨o,x⟩
      change AlgebraOf.eval (σ:=σ) o
        (fun i => f.toFun (e.symm (e (x i)))) =
          f.toFun (e.symm (e (AlgebraOf.eval (σ:=σ) o x)))
      simpa only [Equiv.symm_apply_apply] using (f.preserves o x).symm
    · rintro ⟨⟨x,y⟩,hne⟩
      change f.toFun (e.symm (e x)) ≠ f.toFun (e.symm (e y))
      have hn : f.toFun x ≠ f.toFun y := fun h => hne (hf h)
      simpa only [Equiv.symm_apply_apply] using hn

end
end InvariantsUniversality.ResidualDetector.MixedProfiles
