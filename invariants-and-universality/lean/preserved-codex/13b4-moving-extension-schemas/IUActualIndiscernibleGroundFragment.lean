import IUActualRelativeCoherentOrder
import IUFragment
import IUValuation

/-!
# Ground forcing formulas on a literal relative level

Interpret the public ground fragment by Mathlib formulas. The only
replacement and separation used here are the checked relative schemas.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal
open IUActualGroundForcing
open IUActualGroundForcing.Membership
universe u
attribute [local instance] structureOnX

namespace Forcing
variable {I : Type}
abbrev Env (I : Type) := ∀ W : World.{u}, Val I W → List ZFSet.{u}
def Legal (ρ : Env.{u} I) := ∀ n, DF (I := I) (fun W v => (ρ W v).getD n ∅)
def push (ρ : Env.{u} I) : Env.{u} (I ⊕ Fin 1) :=
  fun W v => (v (.inr 0)).val :: ρ W (v ∘ Sum.inl)

theorem emptyEnv : Legal.{u} (I := I) (fun _ _ => []) := by
  intro n
  simpa only [List.getD, List.getElem?_nil, Option.getD_none] using (DF.zero.{u} (I := I))

theorem Legal.add {ρ : Env.{u} I} (h : Legal ρ) {f : Fn.{u} I} (t : DF f) :
    Legal (I := I) (fun W v => f W v :: ρ W v) := by
  intro n
  cases n with
  | zero => exact t
  | succ n => exact h n

theorem Legal.push {ρ : Env.{u} I} (h : Legal ρ) : Legal (Forcing.push ρ) := by
  intro n
  cases n with
  | zero => exact DF.var (I := I ⊕ Fin 1) (.inr 0)
  | succ n => exact (h n).up

theorem Legal.term {ρ : Env.{u} I} (h : Legal ρ) (t : Term) :
    DF (I := I) (fun W v => t.eval (ρ W v)) := by
  induction t with
  | var n => exact h n
  | pair a b ha hb => exact ha.pair hb

theorem eval_def (φ : Formula) {ρ : Env.{u} I} (h : Legal ρ) :
    DP (I := I) (fun W v => φ.eval W.X (ρ W v)) := by
  induction φ generalizing I with
  | eq a b => exact (h.term a).eq (h.term b)
  | mem a b => exact (h.term a).mem (h.term b)
  | conj _ _ f g => exact (f h).and (g h)
  | disj _ _ f g => exact (f h).or (g h)
  | imp _ _ f g => exact (f h).imp (g h)
  | iff _ _ f g => exact (f h).iff (g h)
  | neg _ f => exact (f h).neg
  | all _ f =>
    apply (f h.push).all.congr
    exact fun _ _ => ⟨fun l x hx => l ⟨x,hx⟩,fun l x => l x.val x.property⟩
  | ex _ f =>
    apply (f h.push).ex.congr
    exact fun _ _ => ⟨fun ⟨x,t⟩ => ⟨x.val,x.property,t⟩,fun ⟨x,hx,t⟩ => ⟨⟨x,hx⟩,t⟩⟩
  | ball a _ f =>
    have z := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
    apply ((z.mem (h.term a).up).imp (f h.push)).all.congr
    exact fun W v => ⟨fun l x hx => l ⟨x,W.tr.mem_trans hx ((h.term a).1 W v)⟩ hx,
      fun l x hx => l x.val hx⟩
  | bex a _ f =>
    have z := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
    apply ((z.mem (h.term a).up).and (f h.push)).ex.congr
    exact fun W v => ⟨fun ⟨x,hx,t⟩ => ⟨x.val,hx,t⟩,
      fun ⟨x,hx,t⟩ => ⟨⟨x,W.tr.mem_trans hx ((h.term a).1 W v)⟩,hx,t⟩⟩

/-- A free variable in the public de Bruijn builders. -/
def free (i : ℕ) : Tm := fun n => .var (n+i)

variable {C O p a b : Fn.{u} I}

theorem eq_def (hc : DF C) (ho : DF O) (hp : DF p) (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => EqFormula.Forced W.X (C W v) (O W v) (p W v) (a W v) (b W v)) :=
  eval_def (forced (free 0) (free 1) (free 2) (free 3) (free 4) 0)
    (((((emptyEnv.add hb).add ha).add hp).add ho).add hc)

theorem mem_def (hc : DF C) (ho : DF O) (hp : DF p) (ha : DF a) (hb : DF b) :
    DP (I := I) (fun W v => DecisionFormula.Member W.X (C W v) (O W v) (p W v) (a W v) (b W v)) :=
  eval_def (forcesMem (free 0) (free 1) (free 2) (free 3) (free 4) 0)
    (((((emptyEnv.add hb).add ha).add hp).add ho).add hc)

end Forcing

namespace World
open Forcing
variable (W : World.{u}) {n : ℕ}

theorem forceSeparate {d : ZFSet.{u}} (hd : d ∈ W.X) (p : Fin n → ↥W.X)
    {F : Pr.{u} (Fin (n+1))} (h : DP F) {φ : ZFSet.{u} → Prop}
    (spec : ∀ z : W.X, F W (Fin.cons z p) ↔ φ z.val) : DecisionFormula.Separate W.X d φ := by
  obtain ⟨ψ,t⟩ := h
  obtain ⟨s,hs⟩ := W.H.separation W.inc W.good W.bound W.small ⟨_,hd⟩ p ψ
  exact ⟨s.val,s.property,fun z hz => (hs ⟨z,hz⟩).trans
    (and_congr_right fun _ => (t W _).trans (spec ⟨z,hz⟩))⟩

theorem forceReplace (p : Fin n → ↥W.X)
    {F : Pr.{u} (Fin (n+2))} (h : DP F) {φ : ZFSet.{u} → ZFSet.{u} → Prop}
    (spec : ∀ y x : W.X, F W (Fin.cons y (Fin.cons x p)) ↔ φ x.val y.val) :
    CheckFormula.Replace W.X φ := by
  obtain ⟨ψ,t⟩ := h
  intro d hd total
  have eq (y x : W.X) : ψ.Realize (Fin.cons y (Fin.cons x p)) ↔ φ x.val y.val :=
    (t W _).trans (spec y x)
  have uniq (x : W.X) (hx : x.val ∈ d) : ∃! y : W.X, ψ.Realize (Fin.cons y (Fin.cons x p)) := by
    obtain ⟨y,hy,r,s⟩ := total x.val hx
    exact ⟨⟨_,hy⟩,(eq _ x).mpr r,fun z hz => Subtype.ext (s _ z.property ((eq z x).mp hz))⟩
  obtain ⟨s,hs⟩ := W.H.functional_replacement W.inc W.good W.bound W.small ⟨_,hd⟩ p ψ uniq
  refine ⟨s.val,s.property,fun y hy => (hs ⟨y,hy⟩).trans ?_⟩
  exact ⟨fun ⟨x,hx,t⟩ => ⟨x.val,hx,(eq ⟨y,hy⟩ x).mp t⟩,
    fun ⟨x,hx,t⟩ => ⟨⟨x,W.tr.mem_trans hx hd⟩,hx,(eq ⟨y,hy⟩ _).mpr t⟩⟩

theorem groundChecks : CheckFragment W.X where
  upair := fun _ _ h g => W.ins h (W.singleton g)
  sUnion := fun _ h => W.big h
  prod := fun _ _ h g => W.product h g
  graphs := by
    intro C hc
    have v := DF.var.{u} (I := Fin 3)
    exact W.forceReplace ![⟨C,hc⟩]
      (eval_def (leastGraph (free 2) (free 1) (free 0) 0)
        (((emptyEnv.add (v 2)).add (v 1)).add (v 0))) (fun _ _ => Iff.rfl)
  values := by
    intro F hf
    have v := DF.var.{u} (I := Fin 3)
    exact W.forceReplace ![⟨F,hf⟩] (((v 1).pair (v 0)).mem (v 2)) (fun _ _ => Iff.rfl)
  flipped := by
    intro F hf
    have v := DF.var.{u} (I := Fin 3)
    exact W.forceReplace ![⟨F,hf⟩]
      (eval_def (E (fun t => both (member (pack (free 1) t) (free 2))
        (equal (free 0) (pack t (free 1)))) 0)
        (((emptyEnv.add (v 2)).add (v 1)).add (v 0))) (fun _ _ => Iff.rfl)
  domain := by
    have v := DF.var.{u} (I := Fin 2)
    exact W.forceReplace ![] (eval_def (E (fun t => equal (free 1) (pack (free 0) t)) 0)
      ((emptyEnv.add (v 1)).add (v 0))) (fun _ _ => Iff.rfl)

theorem groundDecisions : DecisionFragment W.X where
  toCheckFragment := W.groundChecks
  certificates := by
    intro C hc O ho A ha D hd
    have v := DF.var.{u} (I := Fin 4)
    exact W.forceSeparate hd ![⟨C,hc⟩,⟨O,ho⟩,⟨A,ha⟩]
      (eval_def (certified (free 1) (free 2) (free 3) (free 0) 0)
        ((((emptyEnv.add (v 3)).add (v 2)).add (v 1)).add (v 0))) (fun _ => Iff.rfl)
  sepWitness := by
    intro C hc O ho a ha b hb
    have v := DF.var.{u} (I := Fin 5)
    exact W.forceSeparate hc ![⟨C,hc⟩,⟨O,ho⟩,⟨a,ha⟩,⟨b,hb⟩]
      (eval_def (decidesWitness (free 1) (free 2) (free 3) (free 4) (free 0) 0)
        (((((emptyEnv.add (v 4)).add (v 3)).add (v 2)).add (v 1)).add (v 0))) (fun _ => Iff.rfl)
  sepEq := by
    intro C hc O ho a ha b hb
    have v := DF.var.{u} (I := Fin 5)
    exact W.forceSeparate hc ![⟨C,hc⟩,⟨O,ho⟩,⟨a,ha⟩,⟨b,hb⟩]
      (eval_def (decidesEq (free 1) (free 2) (free 3) (free 4) (free 0) 0)
        (((((emptyEnv.add (v 4)).add (v 3)).add (v 2)).add (v 1)).add (v 0))) (fun _ => Iff.rfl)

end World
end IU.CardinalFoundation.Relative.Internal
