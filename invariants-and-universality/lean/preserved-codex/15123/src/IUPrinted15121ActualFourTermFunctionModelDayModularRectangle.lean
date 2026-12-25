import IUPrinted15122PrintedUniversalDetectorActualOrdinaryBooleanPowerEmbedding

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

/-- The actual four-generated term-function algebra of the fixed A.
It stays in A's universe even when the syntax sort is larger. -/
def ActualFourTermFunction (σ : Signature.{v}) (A : Type u) [AlgebraOf σ A] :=
  {f : (Fin 4 → A) → A // ∃ t : Term σ (Fin 4), ∀ x, f x = t.eval x}

namespace ActualFourTermFunction
variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]
local notation "F" => ActualFourTermFunction σ A

def ofTerm (t : Term σ (Fin 4)) : F :=
  ⟨t.eval,⟨t,fun _ => rfl⟩⟩

noncomputable instance : AlgebraOf σ F where
  eval o a := Subtype.mk (fun x => AlgebraOf.eval (σ := σ) o (fun j => (a j).val x)) (by
    let t : Fin (σ.arity o) → Term σ (Fin 4) := fun j => Classical.choose (a j).property
    refine ⟨Term.app o t,fun x => ?_⟩
    exact congrArg (AlgebraOf.eval (σ := σ) (A := A) o)
      (funext (fun j => Classical.choose_spec (a j).property x)))

def var (i : Fin 4) : F := ofTerm (Term.var i)

@[simp] theorem var_value (i : Fin 4) (x : Fin 4 → A) :
    (var (σ := σ) i : F).val x = x i := rfl

theorem evaluation_preserves_terms {m : ℕ} (t : Term σ (Fin m)) (q : Fin m → F)
    (x : Fin 4 → A) : (t.eval q).val x = t.eval (fun i => (q i).val x) := by
  induction t with
  | var i => rfl
  | app o terms ih =>
    exact congrArg (AlgebraOf.eval (σ := σ) (A := A) o) (funext ih)

theorem models {T : Set (Equation σ)} (hA : ModelsEquations T A) :
    ModelsEquations T F := by
  intro e he q
  apply Subtype.ext
  funext x
  exact (evaluation_preserves_terms e.left q x).trans
      ((hA e he (fun i => (q i).val x)).trans (evaluation_preserves_terms e.right q x).symm)

/-- This is the common kernel of actual evaluations at the indicated
assignments. It is an ordinary compatible congruence, including for
nullary operations. -/
def onAssignments (P : (Fin 4 → A) → Prop) : Congruence σ F where
  Rel f g := ∀ x, P x → f.val x = g.val x
  refl _ _ _ := rfl
  symm h x hx := (h x hx).symm
  trans h k x hx := (h x hx).trans (k x hx)
  compatible o f g h x hx :=
    congrArg (AlgebraOf.eval (σ := σ) (A := A) o) (funext (fun j => h j x hx))

def dayAlpha : Congruence σ F := onAssignments (fun x => x 0 = x 3 ∧ x 1 = x 2)
def dayBeta : Congruence σ F := onAssignments (fun x => x 0 = x 1 ∧ x 2 = x 3)
def dayGamma : Congruence σ F := onAssignments (fun x => x 1 = x 2)

theorem dayGamma_le_dayAlpha : dayGamma (σ := σ) (A := A) ≤ dayAlpha :=
  fun _ _ h x hx => h x hx.2

/-- The original modular rectangle on the four genuine projections.
No term sequence or permutability premise is supplied here. -/
theorem day_modular_rectangle {T : Set (Equation σ)} (hA : ModelsEquations T A)
    (hT : EquationsCongruenceModular T A) :
    ((dayAlpha (σ := σ) (A := A) ⊓ dayBeta) ⊔ dayGamma).Rel (var 0) (var 3) := by
  let _ : IsModularLattice (Congruence σ F) := hT F (models hA)
  let a : Congruence σ F := dayAlpha
  let b : Congruence σ F := dayBeta
  let c : Congruence σ F := dayGamma
  have h03 : a.Rel (var 0) (var 3) := fun _ hx => hx.1
  have h01 : b.Rel (var 0) (var 1) := fun _ hx => hx.1
  have h12 : c.Rel (var 1) (var 2) := fun _ hx => hx
  have h23 : b.Rel (var 2) (var 3) := fun _ hx => hx.2
  have hb : b ≤ b ⊔ c := le_sup_left
  have hc : c ≤ b ⊔ c := le_sup_right
  have h : (a ⊓ (b ⊔ c)).Rel (var 0) (var 3) :=
    ⟨h03,(b ⊔ c).trans (hb h01) ((b ⊔ c).trans (hc h12) (hb h23))⟩
  have hca : c ≤ a := dayGamma_le_dayAlpha
  change ((a ⊓ b) ⊔ c).Rel (var 0) (var 3)
  have hmod := sup_inf_assoc_of_le b hca
  rw [sup_comm b c,inf_comm a (c ⊔ b),hmod,inf_comm b a,sup_comm c (a ⊓ b)] at h
  exact h

end ActualFourTermFunction
end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.ActualFourTermFunction.models
#print axioms InvariantsUniversality.ResidualDetector.ActualFourTermFunction.day_modular_rectangle
