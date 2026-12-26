import Relative922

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

def req (i : ℕ) := i ∈ requirement

theorem reqHigh : High req := high_index.mpr requirement_code

def task (n : ℕ) := left n
def memo (n : ℕ) := left (right n)
def key (n : ℕ) := left (right (right n))
def pt (n : ℕ) := right (right (right n))

def tuple (i a b c : ℕ) := pair i (pair a (pair b c))

theorem ct : Computable task := pl.to_comp
theorem cm : Computable memo := pl.to_comp.comp pr.to_comp
theorem ck : Computable key := pl.to_comp.comp (pr.to_comp.comp pr.to_comp)
theorem cp : Computable pt := pr.to_comp.comp (pr.to_comp.comp pr.to_comp)

def base (n : ℕ) := req (task n) ∧ Masked (memo n) ∧ Masked (key n) ∧ Good (pt n)
noncomputable def prev (n : ℕ) := line (memo n)
noncomputable def current (n : ℕ) := condOf (key n)

variable (R : Ranking req)

def solves (n : ℕ) := base n ∧ Condition (current n) ∧
  (∀ j, R.before j (task n) → Below (current n) (prev n j)) ∧
  onCube (left (task n)) (current n) (read (pt n))

def agrees (i a b : ℕ) := ∀ j, R.before j i → prev a j = prev b j

theorem high_base : High base := (reqHigh.sub ct).and
  ((masked_high.sub cm).and ((masked_high.sub ck).and (good_high.sub cp)))

variable {α : Type} [Primcodable α] {d : α → Prop}

theorem order_two {i j : α → ℕ} (hi : Computable i) (hj : Computable j)
    (h : ∀ u, d u → req (j u)) : Two d (fun u => R.before (i u) (j u)) :=
  ⟨⟨_,R.low.sub (hi.pair hj),fun _ _ => Iff.rfl⟩,
    ⟨_,R.reverse.sub (hi.pair hj),fun u hu => R.dual (h u hu)⟩⟩

theorem condition_two : Two base (fun n => Condition (current n)) := by
  unfold Condition current condOf
  apply Two.all
  apply Two.all
  apply Two.all
  apply Two.ex
  apply Two.and
  · exact Two.atom (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).computablePred
  exact Two.hole (ck.comp (fst.comp (fst.comp (fst.comp fst))))
    (Primrec₂.natPair.to_comp.comp (snd.comp (fst.comp (fst.comp fst)))
      (column_pr.to_comp.comp (snd.comp (fst.comp fst)) snd)) (fun _ h => h.2.2.1)

theorem below_two :
    Two base (fun n => ∀ j, R.before j (task n) → Below (current n) (prev n j)) := by
  apply Two.all
  apply (order_two R snd (ct.comp fst) (fun _ h => h.1)).imp
  unfold Below current prev condOf line
  apply Two.all
  apply Two.ex
  apply Two.all
  apply Two.imp
  · exact Two.atom (Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).computablePred
  have c : Computable (fun z : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.1.1) :=
    fst.comp (fst.comp (fst.comp fst))
  have i := Primrec₂.natPair.to_comp.comp
    (show Computable (fun z : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => z.1.1.2) from
      snd.comp (fst.comp fst)) snd
  have j := Primrec₂.natPair.to_comp.comp (snd.comp (fst.comp (fst.comp fst))) i
  apply Two.or
  · exact Two.hole (cm.comp c) j (fun _ h => h.2.1)
  exact Two.bits (ck.comp c) (cm.comp c) i j (fun _ h => ⟨h.2.2.1,h.2.1⟩)

theorem high_solves : High (solves R) := by
  obtain ⟨t⟩ := trace_exists
  have a : Rel base (fun n => ¬onCube (left (task n)) (current n) (read (pt n))) := by
    have l : Low (fun a => ∃ r, t.cubeFail r a) := ⟨_,t.onAr,fun _ => Iff.rfl⟩
    exact ⟨_,l.sub ((pl.to_comp.comp ct).pair (ck.pair cp)),
      fun n h => t.onIff h.1.1.1 h.2.2.1 h.2.2.2⟩
  apply Rel.high _ high_base
  apply (condition_two.neg.or ((below_two R).neg.or a)).congr
  intro i _
  simp only [not_and_or]

theorem agree_two {i a b : α → ℕ} (hi : Computable i) (ha : Computable a) (hb : Computable b)
    (h : ∀ u, d u → req (i u) ∧ base (a u) ∧ base (b u)) :
    Two d (fun u => agrees R (i u) (a u) (b u)) := by
  have f : Two d (fun u => ∀ j, R.before j (i u) →
      ∀ r k, prev (a u) j r k = prev (b u) j r k) := by
    apply Two.all
    apply (order_two R snd (hi.comp fst) (fun _ g => (h _ g).1)).imp
    apply Two.all
    apply Two.all
    have x : Computable (fun u : ((α × ℕ) × ℕ) × ℕ => u.1.1.1) := fst.comp (fst.comp fst)
    have k := Primrec₂.natPair.to_comp.comp
      (show Computable (fun u : ((α × ℕ) × ℕ) × ℕ => u.1.1.2) from snd.comp (fst.comp fst))
      (Primrec₂.natPair.to_comp.comp (snd.comp fst) snd)
    exact Two.bits (cm.comp (ha.comp x)) (cm.comp (hb.comp x)) k k
      (fun _ g => ⟨(h _ g).2.1.2.1,(h _ g).2.2.2.1⟩)
  exact f.same fun _ _ => forall_congr' fun _ => forall_congr' fun _ =>
    (forall_congr' fun _ => funext_iff.symm).trans funext_iff.symm

theorem match_two {i a b : α → ℕ} (hi : Computable i) (ha : Computable a) (hb : Computable b)
    (h : ∀ u, d u → base (a u) ∧ base (b u)) :
    Two d (fun u => prev (a u) (i u) = current (b u)) := by
  have f : Two d (fun u => ∀ r k, prev (a u) (i u) r k = current (b u) r k) := by
    apply Two.all
    apply Two.all
    have x : Computable (fun u : (α × ℕ) × ℕ => u.1.1) := fst.comp fst
    have k : Computable (fun u : (α × ℕ) × ℕ => pair u.1.2 u.2) :=
      Primrec₂.natPair.to_comp.comp (snd.comp fst) snd
    exact Two.bits (cm.comp (ha.comp x)) (ck.comp (hb.comp x))
      (Primrec₂.natPair.to_comp.comp (hi.comp x) k) k
      (fun _ g => ⟨(h _ g).1.2.1,(h _ g).2.2.2.1⟩)
  exact f.same fun _ _ => (forall_congr' fun _ => funext_iff.symm).trans funext_iff.symm

end Stage
end Numerical
end IU922
