import IUActualSurvivalName
import IUActualSurvivalDecision
import IUActualRelativeInterpretedCut

/-! Uniform finite forcing formulas. The unary relation of the evaluated
structure is interpreted by a name, independently of the ground predicate. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

open Relative.Internal.Interpretation
variable {I J : Type} {k : ℕ}

def below (C O p : ZFSet.{u}) (F : ZFSet.{u} → Prop) : Prop :=
  ∃ q ∈ C, ZFSet.pair q p ∈ O ∧ F q

def counter (M C : ZFSet.{u}) (F : ZFSet.{u} → Prop) : Prop :=
  ∃ τ ∈ M, Name M C τ ∧ F τ

def force (M C O R : ZFSet.{u}) (v : I → ZFSet.{u}) :
    ∀ {k : ℕ}, language.BoundedFormula I k → (Fin k → ZFSet.{u}) → ZFSet.{u} → Prop
  | _, .falsum, _, _ => False
  | _, .equal s t, b, p =>
    EqFormula.Forced M C O p (Sum.elim v b (slot s)) (Sum.elim v b (slot t))
  | _, .rel Rel.mem ts, b, p =>
    DecisionFormula.Member M C O p (Sum.elim v b (slot (ts 0))) (Sum.elim v b (slot (ts 1)))
  | _, .rel Rel.pred ts, b, p =>
    DecisionFormula.Member M C O p (Sum.elim v b (slot (ts 0))) R
  | _, .imp φ ψ, b, p =>
    ¬ below C O p (fun q => force M C O R v φ b q ∧ ¬ force M C O R v ψ b q)
  | _, .all φ, b, p =>
    ¬ below C O p (fun q => counter M C (fun τ =>
      ¬ below C O q (force M C O R v φ (Fin.snoc b τ))))

variable {C O p R : Fn.{u} J}

theorem DP.below (hc : DF C) (ho : DF O) (hp : DF p)
    (B : ∀ W : Arena.{u}, Val J W → ZFSet.{u} → Prop)
    (hb : DP (I := J ⊕ Fin 1) (fun W v => B W (v ∘ Sum.inl) (v (.inr 0)).val)) :
    DP (I := J) (fun W v => Survival.below (C W v) (O W v) (p W v) (B W v)) := by
  apply DP.bex hc (fun W v q => ZFSet.pair q (p W v) ∈ O W v ∧ B W v q)
  exact (((DF.var (I := J ⊕ Fin 1) (.inr 0)).pair hp.up).mem ho.up).and hb

theorem DP.counter (hc : DF C)
    (B : ∀ W : Arena.{u}, Val J W → ZFSet.{u} → Prop)
    (hb : DP (I := J ⊕ Fin 1) (fun W v => B W (v ∘ Sum.inl) (v (.inr 0)).val)) :
    DP (I := J) (fun W v => Survival.counter W.X (C W v) (B W v)) := by
  apply DP.exM (fun W v x => Name W.X (C W v) x ∧ B W v x)
  exact (DP.name hc.up (DF.var (I := J ⊕ Fin 1) (.inr 0))).and hb

theorem argument {v : ∀ W : Arena.{u}, Val J W → I → ZFSet.{u}}
    {b : ∀ W : Arena.{u}, Val J W → Fin k → ZFSet.{u}}
    (hv : ∀ i, DF (I := J) (fun W w => v W w i))
    (hb : ∀ i, DF (I := J) (fun W w => b W w i)) (i : I ⊕ Fin k) :
    DF (I := J) (fun W w => Sum.elim (v W w) (b W w) i) := by
  cases i with
  | inl j => exact hv j
  | inr j => exact hb j

theorem DP.force {v : ∀ W : Arena.{u}, Val J W → I → ZFSet.{u}}
    {b : ∀ W : Arena.{u}, Val J W → Fin k → ZFSet.{u}}
    (φ : language.BoundedFormula I k) (hc : DF C) (ho : DF O) (hr : DF R)
    (hv : ∀ i, DF (I := J) (fun W w => v W w i))
    (hb : ∀ i, DF (I := J) (fun W w => b W w i)) (hp : DF p) :
    DP (I := J) (fun W w => Survival.force W.X (C W w) (O W w) (R W w)
      (v W w) φ (b W w) (p W w)) := by
  induction φ generalizing J with
  | falsum => exact ⟨⊥,fun _ _ => Iff.rfl⟩
  | equal s t => exact DP.forced hc ho hp (argument hv hb (slot s)) (argument hv hb (slot t))
  | rel r ts =>
    cases r with
    | mem => exact DP.member hc ho hp (argument hv hb (slot (ts 0))) (argument hv hb (slot (ts 1)))
    | pred => exact DP.member hc ho hp (argument hv hb (slot (ts 0))) hr
  | imp φ ψ ih jh =>
    simp only [Survival.force]
    apply DP.neg
    apply DP.below hc ho hp (fun W w q =>
      Survival.force W.X (C W w) (O W w) (R W w) (v W w) φ (b W w) q ∧
      ¬ Survival.force W.X (C W w) (O W w) (R W w) (v W w) ψ (b W w) q)
    have q := DF.var.{u} (I := J ⊕ Fin 1) (.inr 0)
    exact (ih hc.up ho.up hr.up (fun i => (hv i).up) (fun i => (hb i).up) q).and
      (jh hc.up ho.up hr.up (fun i => (hv i).up) (fun i => (hb i).up) q).neg
  | @all k φ ih =>
    simp only [Survival.force]
    apply DP.neg
    apply DP.below hc ho hp (fun W w q => Survival.counter W.X (C W w) (fun τ =>
      ¬ Survival.below (C W w) (O W w) q (Survival.force W.X (C W w) (O W w) (R W w)
        (v W w) φ (Fin.snoc (b W w) τ))))
    have q := DF.var.{u} (I := J ⊕ Fin 1) (.inr 0)
    let r := (Sum.inl : J → J ⊕ Fin 1)
    apply DP.counter hc.up (fun W w τ => ¬ Survival.below (C W (w ∘ r)) (O W (w ∘ r))
      (w (.inr 0)).val (Survival.force W.X (C W (w ∘ r)) (O W (w ∘ r)) (R W (w ∘ r))
        (v W (w ∘ r)) φ (Fin.snoc (b W (w ∘ r)) τ)))
    apply DP.neg
    let f : J → (J ⊕ Fin 1) ⊕ Fin 1 := Sum.inl ∘ r
    apply DP.below hc.up.up ho.up.up q.up (fun W w => Survival.force W.X
      (C W (w ∘ f)) (O W (w ∘ f)) (R W (w ∘ f)) (v W (w ∘ f)) φ
      (Fin.snoc (b W (w ∘ f)) (w (.inr 0)).val))
    let g : J → ((J ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1 := Sum.inl ∘ f
    have new := DF.var.{u} (I := ((J ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
    have app (i : Fin (k+1)) : DF (I := ((J ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1)
        (fun W w => Fin.snoc (α := fun _ => ZFSet.{u}) (b W (w ∘ g)) (w (.inl (.inr 0))).val i) := by
      cases i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact DF.var (I := ((J ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1) (.inl (.inr 0))
      | cast i =>
        simp only [Fin.snoc_castSucc]
        exact (hb i).re g
    exact ih (v := fun W w => v W (w ∘ g))
      (b := fun W w => Fin.snoc (α := fun _ => ZFSet.{u}) (b W (w ∘ g)) (w (.inl (.inr 0))).val)
      (hc.re g) (ho.re g) (hr.re g) (fun i => (hv i).re g) app new

end IU.CardinalFoundation.Survival
