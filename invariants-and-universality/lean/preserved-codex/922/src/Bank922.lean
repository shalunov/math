import Records922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

namespace Numerical

open JPCube.Effective (Ar Fn RealVar)
open Computable
namespace Stage

open JPCube.Effective (graphTest)
variable {R : Ranking req} (D : Ranking (solves R))

theorem recorded {a b : ℕ} (ha : record D a) (hb : record D b) (h : R.before (task b) (task a)) :
    prev a (task b) = current b := by
  obtain ⟨c,m⟩ := ha.2 _ h
  have e := record_unique D hb.1.1.1.1 c b (restrict_record D ha h m) hb m.2.1 rfl
  exact m.2.2.2.trans (congrArg current e)

theorem coherent {a b : ℕ} (ha : record D a) (hb : record D b) (h : R.before (task b) (task a)) :
    Below (current a) (current b) := by
  rw [← recorded D ha hb h]
  exact ha.1.1.2.2.1 _ h

def blank : Q := fun _ _ => none

def admitted (q : Q) := q = blank ∨ ∃ a, record D a ∧ q = current a

theorem ordered {L : ℕ → Q} (h : ∀ j, admitted D (L j)) :
    Chain L ∧ ∀ j, Condition (L j) := by
  constructor
  · intro j k
    rcases h j with e|⟨a,ha,ea⟩
    · rw [e]
      exact .inr fun _ => ⟨0,fun _ _ => .inl rfl⟩
    rcases h k with f|⟨b,hb,eb⟩
    · rw [f]
      exact .inl fun _ => ⟨0,fun _ _ => .inl rfl⟩
    rw [ea,eb]
    rcases R.total ha.1.1.1.1 hb.1.1.1.1 with g|g|g
    · exact .inr (coherent D hb ha g)
    · rw [record_unique D hb.1.1.1.1 a b ha hb g rfl]
      exact .inl (Below.refl _)
    exact .inl (coherent D ha hb g)
  intro j
  rcases h j with e|⟨a,ha,e⟩
  · rw [e]
    exact fun _ _ k => ⟨k,le_rfl,rfl⟩
  rw [e]
  exact ha.1.1.2.1

def prior (i : ℕ) (L : ℕ → Q) :=
  (∀ j, R.before j i → ∃ a, record D a ∧ task a = j ∧ L j = current a) ∧
  ∀ j, ¬R.before j i → L j = blank

theorem prior_high {i : ℕ} (hi : req i) {L : ℕ → Q} (h : prior D i L)
    (u : Prop → Prop)
    (p : High (fun n : ℕ => u (0 = right n)))
    (g : ∀ d t : ℕ × ℕ → Prop, Two d t → Two d (fun n => u (t n))) :
    High (fun n => u (graphTest (bank L) n)) := by
  let step := fun n a => record D a ∧ task a = left (left n) ∧
    u (read (key a) (right (left n)) = right n)
  have a : High (fun n => ∃ b, step n b) := by
    apply High.ex
    let d := fun z : ℕ × ℕ => record D z.2
    have f := g d _ (Two.digit (ck.comp snd) (pr.to_comp.comp (pl.to_comp.comp fst))
      (pr.to_comp.comp fst) (fun _ k => k.1.1.1.2.2.1.1))
    exact ((Two.and (Two.atom (Primrec.eq.comp (pl.comp Primrec.snd)
      (pl.comp (pl.comp Primrec.fst))).computablePred) f).neg.high ((high_record D).sub snd))
  have w := (pl.to_comp.comp pl.to_comp).pair (const i)
  refine ((High.imp (R.low.sub w) a).and (High.imp (R.reverse.sub w) p)).iff fun n => ?_
  change ((R.before (left (left n)) i → _) ∧ (R.after (left (left n)) i → _)) ↔ _
  rw [R.dual hi]
  have e : graphTest (bank L) n ↔ tag (mask (L (left (left n))) (right (left n))) = right n :=
    by unfold graphTest bank; rw [tag_encode]; rfl
  rw [e]
  by_cases b : R.before (left (left n)) i
  · obtain ⟨k,hk,ek,l⟩ := h.1 _ b
    have f : tag (mask (L (left (left n))) (right (left n))) =
        read (key k) (right (left n)) := by
      rw [l]
      exact congrFun (retag hk.1.1.1.2.2.1) _
    rw [f]
    constructor
    · intro v
      obtain ⟨j,hj,ej,z⟩ := v.1 b
      rw [← record_unique D (R.prior hi b) j k hj hk ej ek]
      exact z
    exact fun z => ⟨fun _ => ⟨k,hk,ek,z⟩,fun v => (v b).elim⟩
  rw [h.2 _ b]
  exact ⟨fun v => v.2 b,fun v => ⟨fun z => (b z).elim,fun _ => v⟩⟩

theorem prior_hyp {i : ℕ} (hi : req i) {L : ℕ → Q} (h : prior D i L) :
    JPCube.Hyperarithmetic (bank L) := by
  have c := (Primrec.eq.comp (Primrec.const 0) pr).computablePred
  have f := prior_high D hi h id (.atom c) (fun _ _ u => u)
  have g := prior_high D hi h Not (.atom c.not)
    (fun _ _ t => ⟨t.neg,t.pos.congr fun _ _ => not_not.symm⟩)
  exact ⟨g.neg.iff fun _ => not_not, f⟩

end Stage
end Numerical
end IU922
