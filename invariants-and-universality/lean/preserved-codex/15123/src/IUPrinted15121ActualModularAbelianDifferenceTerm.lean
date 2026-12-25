import IUPrinted15121ActualFiniteCongruenceJoinPathAndDayTerms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace InvariantsUniversality.ResidualDetector

universe u v w w'
noncomputable section

namespace Term

def simultaneousSubst {σ : Signature.{v}} {V : Type w} {W : Type w'}
    (t : Term σ V) (s : V → Term σ W) : Term σ W :=
  match t with
  | .var i => s i
  | .app o args => .app o (fun i => simultaneousSubst (args i) s)

theorem eval_simultaneousSubst {σ : Signature.{v}} {V : Type w} {W : Type w'} {A : Type u}
    [AlgebraOf σ A] (t : Term σ V) (s : V → Term σ W) (a : W → A) :
    (t.simultaneousSubst s).eval a = t.eval (fun i => (s i).eval a) := by
  induction t with
  | var i => rfl
  | app o ts ih =>
    exact congrArg (AlgebraOf.eval (σ := σ) (A := A) o) (funext ih)

end Term

namespace ActualDifferenceTerm

variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]

def eval3 (t : Term σ (Fin 3)) (x y z : A) : A := t.eval ![x,y,z]
def eval4 (t : Term σ (Fin 4)) (w x y z : A) : A := t.eval ![w,x,y,z]

/-- The literal abelian term condition on the third column of the same
four-variable term, fixing the other three slots as column parameters. -/
private theorem vary_third (hAb : TermAbelian σ A) (m : Term σ (Fin 4))
    (r s a b c d e f : A)
    (h : eval4 m a b r c = eval4 m d e r f) :
    eval4 m a b s c = eval4 m d e s f := by
  let ids : Fin 4 → Term σ (Fin 1 ⊕ Fin 3) :=
    ![.var (.inr 0),.var (.inr 1),.var (.inl 0),.var (.inr 2)]
  let t := m.simultaneousSubst ids
  have hRead (u x y z : A) : t.eval (Sum.elim (fun _ => u) ![x,y,z]) = eval4 m x y u z :=
    (Term.eval_simultaneousSubst m ids _).trans
      (congrArg (fun a : Fin 4 → A => m.eval a) (funext (fun i => by fin_cases i <;> rfl)))
  have h1 := (hRead r a b c).trans (h.trans (hRead r d e f).symm)
  have h2 := hAb t (fun _ => r) (fun _ => s) ![a,b,c] ![d,e,f] h1
  exact (hRead s a b c).symm.trans (h2.trans (hRead s d e f))

private def stageEven (m : Term σ (Fin 4)) (q : Term σ (Fin 3)) : Term σ (Fin 3) :=
  m.simultaneousSubst ![q,.var 0,.var 1,q]
private def stageOdd (m : Term σ (Fin 4)) (q : Term σ (Fin 3)) : Term σ (Fin 3) :=
  m.simultaneousSubst ![q,.var 1,.var 0,q]

private theorem stageEven_eval (m : Term σ (Fin 4)) (q : Term σ (Fin 3)) (x y z : A) :
    eval3 (stageEven m q) x y z = eval4 m (eval3 q x y z) x y (eval3 q x y z) :=
  (Term.eval_simultaneousSubst m _ _).trans
    (congrArg (fun a : Fin 4 → A => m.eval a) (funext (fun i => by fin_cases i <;> rfl)))

private theorem stageOdd_eval (m : Term σ (Fin 4)) (q : Term σ (Fin 3)) (x y z : A) :
    eval3 (stageOdd m q) x y z = eval4 m (eval3 q x y z) y x (eval3 q x y z) :=
  (Term.eval_simultaneousSubst m _ _).trans
    (congrArg (fun a : Fin 4 → A => m.eval a) (funext (fun i => by fin_cases i <;> rfl)))

private def Diag (m : Term σ (Fin 4)) : Prop :=
  ∀ x y : A, eval4 m x y y x = x

private def EvenState (m : Term σ (Fin 4)) : Prop :=
  ∃ q : Term σ (Fin 3), (∀ x z : A, eval3 q x x z = z) ∧
    ∀ x y : A, eval3 q x y y = eval4 m y y x x

private def OddState (m : Term σ (Fin 4)) : Prop :=
  ∃ q : Term σ (Fin 3), (∀ x z : A, eval3 q x x z = z) ∧
    ∀ x y : A, eval3 q x y y = eval4 m y y y x

private theorem even_advance (hAb : TermAbelian σ A) {m n : Term σ (Fin 4)}
    (hn : Diag (A := A) n) (h : ∀ x y : A, eval4 m y y x x = eval4 n y y x x) :
    EvenState (A := A) m → OddState (A := A) n := by
  rintro ⟨q,h0,h1⟩
  refine ⟨stageEven n q,fun x z => ?_,fun x y => ?_⟩
  · rw [stageEven_eval,h0,hn]
  · rw [stageEven_eval,h1,h]
    let b := eval4 n y y x x
    exact vary_third hAb n x y b x b y y x (hn b x)

private theorem odd_advance (hAb : TermAbelian σ A) {m n : Term σ (Fin 4)}
    (hn : Diag (A := A) n) (h : ∀ x y : A, eval4 m y y y x = eval4 n y y y x) :
    OddState (A := A) m → EvenState (A := A) n := by
  rintro ⟨q,h0,h1⟩
  refine ⟨stageOdd n q,fun x z => ?_,fun x y => ?_⟩
  · rw [stageOdd_eval,h0,hn]
  · rw [stageOdd_eval,h1,h]
    let b := eval4 n y y y x
    exact vary_third hAb n y x b y b y y x (hn b y)

open ActualFourTermFunction
local notation "F" => ActualFourTermFunction σ A

private def rep (f : F) : Term σ (Fin 4) := Classical.choose f.property

private theorem rep_eval (f : F) (a : Fin 4 → A) : (rep f).eval a = f.val a :=
  (Classical.choose_spec f.property a).symm

private theorem diag_of_alpha {f : F} (h : (dayAlpha (σ := σ) (A := A)).Rel (var 0) f) :
    Diag (A := A) (rep f) := by
  intro x y
  exact (rep_eval f ![x,y,y,x]).trans (h ![x,y,y,x] ⟨rfl,rfl⟩).symm

/-- Construct the actual ternary term from the modularity of the
original variety and the equality term condition on A. Both parities
are carried along the genuine path; a reflexive edge supplies the
missing parity, without assuming an alternating path as a hypothesis. -/
theorem exists_actual_malcev_term_of_modular_abelian {T : Set (Equation σ)}
    (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    (hAb : TermAbelian σ A) :
    ∃ d : Term σ (Fin 3), (∀ x z : A, eval3 d x x z = z) ∧
      ∀ x y : A, eval3 d x y y = x := by
  have hp := actual_day_path hA hT
  have states {f : F}
      (h : Congruence.JoinPath (dayAlpha (σ := σ) (A := A) ⊓ dayBeta) dayGamma (var 0) f) :
      (dayAlpha (σ := σ) (A := A)).Rel (var 0) f ∧
        EvenState (A := A) (rep f) ∧ OddState (A := A) (rep f) := by
    induction h with
    | refl =>
      refine ⟨dayAlpha.refl _,⟨Term.var 2,fun _ _ => rfl,fun x y => ?_⟩,
        ⟨Term.var 2,fun _ _ => rfl,fun x y => ?_⟩⟩
      · exact (rep_eval (var 0 : F) ![y,y,x,x]).symm
      · exact (rep_eval (var 0 : F) ![y,y,y,x]).symm
    | @tail f g _ hf ih =>
      rcases ih with ⟨ha,hEven,hOdd⟩
      have hag : (dayAlpha (σ := σ) (A := A)).Rel (var 0) g :=
        dayAlpha.trans ha (hf.elim (fun h => h.1) (fun h => dayGamma_le_dayAlpha h))
      have hDiag := diag_of_alpha hag
      refine ⟨hag,?_⟩
      rcases hf with hb | hg
      · have hstep (x y : A) : eval4 (rep f) y y x x = eval4 (rep g) y y x x :=
          (rep_eval f ![y,y,x,x]).trans ((hb.2 ![y,y,x,x] ⟨rfl,rfl⟩).trans (rep_eval g _).symm)
        have hOdd' := even_advance hAb hDiag hstep hEven
        exact ⟨odd_advance hAb hDiag (fun _ _ => rfl) hOdd',hOdd'⟩
      · have hstep (x y : A) : eval4 (rep f) y y y x = eval4 (rep g) y y y x :=
          (rep_eval f ![y,y,y,x]).trans ((hg ![y,y,y,x] rfl).trans (rep_eval g _).symm)
        have hEven' := odd_advance hAb hDiag hstep hOdd
        exact ⟨hEven',even_advance hAb hDiag (fun _ _ => rfl) hEven'⟩
  obtain ⟨d,hl,hr⟩ := (states hp).2.1
  refine ⟨d,hl,fun x y => ?_⟩
  exact (hr x y).trans (rep_eval (var 3 : F) ![y,y,x,x])

theorem actual_term_abelian_of_zero_total_commutator
    (hδ : ∀ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b → a = b) :
    TermAbelian σ A := by
  intro m n t x x' y y' he
  apply hδ
  apply Congruence.totalCommutator_term_condition t x x' y y'
  rw [he]
  exact Congruence.totalCommutator.refl _

theorem exists_actual_malcev_term_of_modular_zero_total_commutator {T : Set (Equation σ)}
    (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    (hδ : ∀ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b → a = b) :
    ∃ d : Term σ (Fin 3), (∀ x z : A, eval3 d x x z = z) ∧
      ∀ x y : A, eval3 d x y y = x :=
  exists_actual_malcev_term_of_modular_abelian hA hT (actual_term_abelian_of_zero_total_commutator hδ)

end ActualDifferenceTerm
end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.ActualDifferenceTerm.exists_actual_malcev_term_of_modular_zero_total_commutator
