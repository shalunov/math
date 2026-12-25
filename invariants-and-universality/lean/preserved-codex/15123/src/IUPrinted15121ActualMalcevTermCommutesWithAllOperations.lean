import IUPrinted15121ActualModularAbelianDifferenceTerm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

namespace InvariantsUniversality.ResidualDetector.ActualDifferenceTerm

universe u v w w'
noncomputable section

variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]

/-- The same abelian condition after actual finite reindexing of the
row and column variables. Parameters may be repeated. -/
theorem term_abelian_fintype (hAb : TermAbelian σ A)
    {V : Type w} {W : Type w'} [Fintype V] [Fintype W]
    (t : Term σ (V ⊕ W)) (x x' : V → A) (y y' : W → A)
    (he : t.eval (Sum.elim x y) = t.eval (Sum.elim x y')) :
    t.eval (Sum.elim x' y) = t.eval (Sum.elim x' y') := by
  let e := Fintype.equivFin V
  let f := Fintype.equivFin W
  let t' : Term σ (Fin (Fintype.card V) ⊕ Fin (Fintype.card W)) :=
    t.simultaneousSubst (fun i => Term.var (Sum.map e f i))
  have read (a : V → A) (b : W → A) :
      t'.eval (Sum.elim (a ∘ e.symm) (b ∘ f.symm)) = t.eval (Sum.elim a b) := by
    refine (Term.eval_simultaneousSubst t _ _).trans (congrArg (fun q => t.eval q) (funext ?_))
    intro i
    cases i with
    | inl i => exact congrArg a (e.symm_apply_apply i)
    | inr i => exact congrArg b (f.symm_apply_apply i)
  have e1 := (read x y).trans (he.trans (read x y').symm)
  have e2 := hAb t' (x ∘ e.symm) (x' ∘ e.symm) (y ∘ f.symm) (y' ∘ f.symm) e1
  exact (read x' y).symm.trans (e2.trans (read x' y'))

theorem eval_subst3 {V : Type w} (d : Term σ (Fin 3))
    (t₁ t₂ t₃ : Term σ V) (a : V → A) :
    (d.simultaneousSubst ![t₁,t₂,t₃]).eval a =
      eval3 d (t₁.eval a) (t₂.eval a) (t₃.eval a) :=
  (Term.eval_simultaneousSubst d _ a).trans
    (congrArg (fun q : Fin 3 → A => d.eval q)
      (funext (fun i => by fin_cases i <;> rfl)))

structure Malcev (d : Term σ (Fin 3)) (A : Type u) [AlgebraOf σ A] : Prop where
  left : ∀ x z : A, eval3 d x x z = z
  right : ∀ x y : A, eval3 d x y y = x

/-- The ternary translations cancel in inverse pairs; this is
deduced from the original term condition, not from a supplied group. -/
theorem cancel_translation (hAb : TermAbelian σ A) (d : Term σ (Fin 3))
    (hd : Malcev d A) (x a b : A) :
    eval3 d (eval3 d x a b) b a = x := by
  let x₀ : Term σ (Fin 1 ⊕ Fin 2) := .var (.inl 0)
  let a₀ : Term σ (Fin 1 ⊕ Fin 2) := .var (.inr 0)
  let b₀ : Term σ (Fin 1 ⊕ Fin 2) := .var (.inr 1)
  let t := d.simultaneousSubst ![d.simultaneousSubst ![x₀,a₀,b₀],b₀,a₀]
  have read (w a b : A) :
      t.eval (Sum.elim (fun _ => w) ![a,b]) = eval3 d (eval3 d w a b) b a := by
    change (d.simultaneousSubst ![d.simultaneousSubst ![x₀,a₀,b₀],b₀,a₀]).eval
      (Sum.elim (fun _ => w) ![a,b]) = _
    rw [eval_subst3,eval_subst3] <;> rfl
  have h0 : t.eval (Sum.elim (fun _ => a) ![a,b]) = t.eval (Sum.elim (fun _ => a) ![a,a]) := by
    simp only [read,hd.left]
  have h := hAb t (fun _ => a) (fun _ => x) ![a,b] ![a,a] h0
  simpa only [read,hd.right] using h

/-- In the actual equality term condition a Mal'cev term commutes
with every original finitary term. This is the required total-
congruence case of the affine calculation. -/
theorem commutes_with_actual_terms (hAb : TermAbelian σ A) (d : Term σ (Fin 3))
    (hd : Malcev d A) {n : ℕ} (t : Term σ (Fin n)) (x y z : Fin n → A) :
    t.eval (fun i => eval3 d (x i) (y i) (z i)) =
      eval3 d (t.eval x) (t.eval y) (t.eval z) := by
  let W := (Fin n ⊕ Fin n) ⊕ Fin 2
  let level (q : Fin n → A) (r : Fin n → A) : W → A :=
    Sum.elim (Sum.elim q r) ![t.eval r,t.eval q]
  let a (i : Fin n) : Term σ (Fin n ⊕ W) := .var (.inl i)
  let b (i : Fin n) : Term σ (Fin n ⊕ W) := .var (.inr (.inl (.inl i)))
  let c (i : Fin n) : Term σ (Fin n ⊕ W) := .var (.inr (.inl (.inr i)))
  let c₀ : Term σ (Fin n ⊕ W) := .var (.inr (.inr 0))
  let c₁ : Term σ (Fin n ⊕ W) := .var (.inr (.inr 1))
  let inner := t.simultaneousSubst (fun i => d.simultaneousSubst ![a i,b i,c i])
  let outer := d.simultaneousSubst ![inner,c₀,c₁]
  have readInner (p q r : Fin n → A) :
      inner.eval (Sum.elim p (level q r)) = t.eval (fun i => eval3 d (p i) (q i) (r i)) :=
    (Term.eval_simultaneousSubst t _ _).trans
      (congrArg (fun s : Fin n → A => t.eval s)
        (funext (fun i => eval_subst3 d (a i) (b i) (c i) _)))
  have readOuter (p q r : Fin n → A) :
      outer.eval (Sum.elim p (level q r)) =
        eval3 d (t.eval (fun i => eval3 d (p i) (q i) (r i))) (t.eval r) (t.eval q) :=
    (eval_subst3 d inner c₀ c₁ _).trans
      (congrArg (fun s => eval3 d s (t.eval r) (t.eval q)) (readInner p q r))
  have h0 : outer.eval (Sum.elim y (level y z)) = outer.eval (Sum.elim y (level y y)) := by
    simp only [readOuter,hd.left]
  have h1 := term_abelian_fintype hAb outer y x (level y z) (level y y) h0
  have h2 : eval3 d (t.eval (fun i => eval3 d (x i) (y i) (z i))) (t.eval z) (t.eval y) =
      t.eval x := by
    simpa only [readOuter,hd.right] using h1
  exact (cancel_translation hAb d hd _ _ _).symm.trans
    (congrArg (fun s => eval3 d s (t.eval y) (t.eval z)) h2)

/-- Its literal 3×3 interchange law is the case of the same term
in both slots, not an extra mediality axiom. -/
theorem self_interchange (hAb : TermAbelian σ A) (d : Term σ (Fin 3))
    (hd : Malcev d A) (a b c e f g h i j : A) :
    eval3 d (eval3 d a b c) (eval3 d e f g) (eval3 d h i j) =
      eval3 d (eval3 d a e h) (eval3 d b f i) (eval3 d c g j) := by
  have he : (fun k => eval3 d (![a,e,h] k) (![b,f,i] k) (![c,g,j] k)) =
      ![eval3 d a b c,eval3 d e f g,eval3 d h i j] := by
    funext k
    fin_cases k <;> rfl
  exact (congrArg (fun s : Fin 3 → A => d.eval s) he).symm.trans
    (commutes_with_actual_terms hAb d hd d ![a,e,h] ![b,f,i] ![c,g,j])

end
end InvariantsUniversality.ResidualDetector.ActualDifferenceTerm

#print axioms InvariantsUniversality.ResidualDetector.ActualDifferenceTerm.commutes_with_actual_terms
#print axioms InvariantsUniversality.ResidualDetector.ActualDifferenceTerm.self_interchange
