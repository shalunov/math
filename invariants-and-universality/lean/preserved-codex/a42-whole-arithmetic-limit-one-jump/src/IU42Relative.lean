/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Relative-computation combinators for Appendix A.4.2.
The encoded proofs adapt Mathlib.Computability.Partrec (Mario Carneiro et al.,
Apache-2.0) from Partrec to the same constructors of Nat.RecursiveIn.
-/
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.TuringDegree

open Encodable Part
set_option autoImplicit false

variable {O : Set (ℕ →. ℕ)}
variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

theorem Nat.RecursiveIn.prec' {f g h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f)
    (hg : Nat.RecursiveIn O g) (hh : Nat.RecursiveIn O h) :
    Nat.RecursiveIn O fun a => (f a).bind fun n => n.rec (g a)
      fun y IH => do {let i ← IH; h (Nat.pair a (Nat.pair y i))} :=
  ((Nat.RecursiveIn.prec hg hh).comp (Nat.RecursiveIn.pair
    (Nat.Partrec.some.recursiveIn) hf)).of_eq fun a =>
    Part.ext fun s => by simp [Seq.seq]

namespace RecursiveIn

set_option backward.isDefEq.respectTransparency false in
theorem bind {f : α →. β} {g : α → β →. σ} (hf : RecursiveIn O f) (hg : RecursiveIn₂ O g) :
    RecursiveIn O fun a => (f a).bind (g a) :=
  (Nat.RecursiveIn.comp hg (Nat.RecursiveIn.pair Nat.Partrec.some.recursiveIn hf)).of_eq fun n => by
    rcases e : decode (α := α) n <;> simp [Seq.seq, e, encodek]

theorem map {f : α →. β} {g : α → β → σ} (hf : RecursiveIn O f) (hg : ComputableIn₂ O g) :
    RecursiveIn O fun a => (f a).map (g a) := by
  simpa [bind_some_eq_map] using
    RecursiveIn.bind (g := fun a x => Part.some (g a x)) hf hg

theorem comp {f : β →. σ} {g : α → β} (hf : RecursiveIn O f) (hg : ComputableIn O g) :
    RecursiveIn O fun a => f (g a) :=
  (Nat.RecursiveIn.comp hf hg).of_eq fun n => by
    simp only [map_some, bind_eq_bind]
    rcases e : decode (α := α) n with - | a <;> simp [encodek]

theorem natRec {f : α → ℕ} {g : α →. σ} {h : α → ℕ × σ →. σ}
    (hf : ComputableIn O f) (hg : RecursiveIn O g) (hh : RecursiveIn₂ O h) :
    RecursiveIn O fun a => (f a).rec (g a) fun y IH => IH.bind fun i => h a (y, i) :=
  (Nat.RecursiveIn.prec' hf hg hh).of_eq fun n => by
    rcases e : decode (α := α) n with - | a
    · simp
    · simp only [coe_some, bind_some]
      induction f a <;> simp_all

set_option backward.isDefEq.respectTransparency false in
theorem rfind {p : α → ℕ →. Bool} (hp : RecursiveIn₂ O p) :
    RecursiveIn O fun a => Nat.rfind (p a) :=
  (Nat.RecursiveIn.rfind <|
    RecursiveIn.map (f := fun q : α × ℕ => p q.1 q.2) hp
      ((Primrec.dom_bool fun b => cond b 0 1).comp Primrec.snd).to₂.computableIn₂).of_eq
    fun n => by
    rcases e : decode (α := α) n <;> simp [e, Nat.rfind_zero_none, map_map, map_id']

end RecursiveIn

namespace ComputableIn

theorem of_eq {f g : α → β} (hf : ComputableIn O f) (h : ∀ x, f x = g x) :
    ComputableIn O g := (funext h : f = g) ▸ hf

theorem pair {f : α → β} {g : α → γ} (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O fun a => (f a, g a) :=
  (Nat.RecursiveIn.pair hf hg).of_eq fun n => by cases decode (α := α) n <;> simp [Seq.seq]

theorem comp {f : β → γ} {g : α → β} (hf : ComputableIn O f) (hg : ComputableIn O g) :
    ComputableIn O fun a => f (g a) := hf.recursiveIn.comp hg

theorem to₂ {f : α × β → γ} (hf : ComputableIn O f) :
    ComputableIn₂ O fun a b => f (a,b) := hf

theorem natRec {f : α → ℕ} {g : α → σ} {h : α → ℕ × σ → σ}
    (hf : ComputableIn O f) (hg : ComputableIn O g) (hh : ComputableIn₂ O h) :
    ComputableIn O fun a => Nat.rec (motive := fun _ => σ) (g a) (fun y IH => h a (y, IH)) (f a) :=
  (RecursiveIn.natRec hf hg.recursiveIn hh.recursiveIn₂).of_eq fun a => by
    simp
    induction f a <;> simp [*]

theorem ofOption {f : α → Option β} (hf : ComputableIn O f) :
    RecursiveIn O fun a => (f a : Part β) :=
  (Nat.RecursiveIn.comp Nat.Partrec.ppred.recursiveIn hf).of_eq fun n => by
    rcases decode (α := α) n with - | a <;> simp
    cases f a <;> simp

theorem subst {O' : Set (ℕ →. ℕ)} {f : α → β} (hf : ComputableIn O f)
    (h : ∀ g ∈ O, Nat.RecursiveIn O' g) : ComputableIn O' f :=
  Nat.RecursiveIn.subst hf h

end ComputableIn

theorem ComputableIn₂.comp {f : β → γ → σ} {g : α → β} {h : α → γ}
    (hf : ComputableIn₂ O f) (hg : ComputableIn O g) (hh : ComputableIn O h) :
    ComputableIn O fun a => f (g a) (h a) :=
  ComputableIn.comp (f := fun p : β × γ => f p.1 p.2) hf (hg.pair hh)

theorem RecursiveIn.rfindOpt {f : α → ℕ → Option σ} (hf : ComputableIn₂ O f) :
    RecursiveIn O fun a => Nat.rfindOpt (f a) :=
  (RecursiveIn.rfind
    (ComputableIn.comp Primrec.option_isSome.computableIn
      (g := fun q : α × ℕ => f q.1 q.2) hf).to₂.recursiveIn₂).bind
    (g := fun a n => (f a n : Part σ))
    (ComputableIn.ofOption (f := fun q : α × ℕ => f q.1 q.2) hf)

namespace IUA42
abbrev Tape := ℕ → Bool
abbrev oracle (y : Tape) : ℕ →. ℕ := fun n => Part.some (y n).toNat
abbrev bits (y : Tape) := ({oracle y} : Set (ℕ →. ℕ))
abbrev Red (x y : Tape) : Prop := TuringReducible (oracle x) (oracle y)
def Same (x y : Tape) : Prop := Red x y ∧ Red y x

theorem red_refl (x : Tape) : Red x x := .refl _
theorem red_trans {x y z : Tape} (h : Red x y) (k : Red y z) : Red x z :=
  TuringReducible.trans h k

theorem lower {x y : Tape} {f : α → β} (h : Red x y) (k : ComputableIn (bits x) f) :
    ComputableIn (bits y) f :=
  k.subst (fun g hg => by rw [Set.mem_singleton_iff.mp hg]; exact RecursiveIn.iff_nat.mp h)

theorem read {x y : Tape} (h : Red x y) : ComputableIn (bits y) (fun n => (x n).toNat) :=
  h

theorem ofRead {x y : Tape} (h : ComputableIn (bits y) (fun n => (x n).toNat)) : Red x y :=
  h

theorem readBit {x y : Tape} (h : Red x y) : ComputableIn (bits y) x := by
  apply ((Primrec.beq.comp .id (.const (1 : ℕ))).computableIn.comp (read h)).of_eq
  intro i
  cases x i <;> rfl

theorem redBit {x y : Tape} (h : ComputableIn (bits y) x) : Red x y :=
  ofRead ((Primrec.dom_bool Bool.toNat).computableIn.comp h)

end IUA42
