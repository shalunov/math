import E0Category
import DJKEmbedding
import Mathlib.Order.WellFounded
import AnalyticHull
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Pairing
import IUHyperfiniteFiniteClassRowsStock
import AnalyticQuotaStandard
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Basic.Denumerable
import Mathlib.Logic.Encodable.Pi
import Batteries.Tactic.GeneralizeProofs
import Mathlib.Basic.Rel
import Mathlib.Data.Part
import Mathlib.Data.Nat.PSub
import Mathlib.SetTheory.Ordinal.Family
import PrintedSeparateAccuracies
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.MeasureTheory.Measure.Prokhorov
import QuotaFeas
import PrintedOddsAdditiveSubgroups
import PrintedClassHitTestIncidence843
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
section
/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/


/-!
# The primitive recursive functions

The primitive recursive functions are the least collection of functions
`ℕ → ℕ` which are closed under projections (using the `pair`
pairing function), composition, zero, successor, and primitive recursion
(i.e. `Nat.rec` where the motive is `C n := ℕ`).

We can extend this definition to a large class of basic types by
using canonical encodings of types as natural numbers (Gödel numbering),
which we implement through the type class `Encodable`. (More precisely,
we need that the composition of encode with decode yields a
primitive recursive function, so we have the `Primcodable` type class
for this.)

In the above, the pairing function is primitive recursive by definition.
This deviates from the textbook definition of primitive recursive functions,
which instead work with *`n`-ary* functions. We formalize the textbook
definition in `Nat.Primrec'`. `Nat.Primrec'.prim_iff` then proves it is
equivalent to our chosen formulation. For more discussion of this and
other design choices in this formalization, see [carneiro2019].

## Main definitions

- `Nat.Primrec f`: `f` is primitive recursive, for functions `f : ℕ → ℕ`
- `Primrec f`: `f` is primitive recursive, for functions between `Primcodable` types
- `Primcodable α`: well-behaved encoding of `α` into `ℕ`, i.e. one such that roundtripping through
  the encoding functions adds no computational power

## References

* [Mario Carneiro, *Formalizing computability theory via partial recursive functions*][carneiro2019]
-/


open Denumerable Encodable Function

namespace Nat

/-- Calls the given function on a pair of entries `n`, encoded via the pairing function. -/
@[simp, reducible]
def unpaired {α} (f : ℕ → ℕ → α) (n : ℕ) : α :=
  f n.unpair.1 n.unpair.2

/-- The primitive recursive functions `ℕ → ℕ`. -/
protected inductive Primrec : (ℕ → ℕ) → Prop
  | zero : Nat.Primrec fun _ => 0
  | protected succ : Nat.Primrec succ
  | left : Nat.Primrec fun n => n.unpair.1
  | right : Nat.Primrec fun n => n.unpair.2
  | pair {f g} : Nat.Primrec f → Nat.Primrec g → Nat.Primrec fun n => pair (f n) (g n)
  | comp {f g} : Nat.Primrec f → Nat.Primrec g → Nat.Primrec fun n => f (g n)
  | prec {f g} :
      Nat.Primrec f →
        Nat.Primrec g →
          Nat.Primrec (unpaired fun z n => n.rec (f z) fun y IH => g <| pair z <| pair y IH)

namespace Primrec

theorem of_eq {f g : ℕ → ℕ} (hf : Nat.Primrec f) (H : ∀ n, f n = g n) : Nat.Primrec g :=
  (funext H : f = g) ▸ hf

theorem const : ∀ n : ℕ, Nat.Primrec fun _ => n
  | 0 => zero
  | n + 1 => Primrec.succ.comp (const n)

protected theorem id : Nat.Primrec id :=
  (left.pair right).of_eq fun n => by simp

theorem prec1 {f} (m : ℕ) (hf : Nat.Primrec f) :
    Nat.Primrec fun n => n.rec m fun y IH => f <| Nat.pair y IH :=
  ((prec (const m) (hf.comp right)).comp (zero.pair Primrec.id)).of_eq fun n => by simp

theorem casesOn1 {f} (m : ℕ) (hf : Nat.Primrec f) : Nat.Primrec (Nat.casesOn · m f) :=
  (prec1 m (hf.comp left)).of_eq <| by simp

theorem casesOn' {f g} (hf : Nat.Primrec f) (hg : Nat.Primrec g) :
    Nat.Primrec (unpaired fun z n => n.casesOn (f z) fun y => g <| Nat.pair z y) :=
  (prec hf (hg.comp (pair left (left.comp right)))).of_eq fun n => by simp

protected theorem swap : Nat.Primrec (unpaired (swap Nat.pair)) :=
  (pair right left).of_eq fun n => by simp

theorem swap' {f} (hf : Nat.Primrec (unpaired f)) : Nat.Primrec (unpaired (swap f)) :=
  (hf.comp .swap).of_eq fun n => by simp

theorem pred : Nat.Primrec pred :=
  (casesOn1 0 Primrec.id).of_eq fun n => by cases n <;> simp [*]

theorem add : Nat.Primrec (unpaired (· + ·)) :=
  (prec .id ((Primrec.succ.comp right).comp right)).of_eq fun p => by
    simp; induction p.unpair.2 <;> simp [*, Nat.add_assoc]

theorem sub : Nat.Primrec (unpaired (· - ·)) :=
  (prec .id ((pred.comp right).comp right)).of_eq fun p => by
    simp; induction p.unpair.2 <;> simp [*, Nat.sub_add_eq]

theorem mul : Nat.Primrec (unpaired (· * ·)) :=
  (prec zero (add.comp (pair left (right.comp right)))).of_eq fun p => by
    simp; induction p.unpair.2 <;> simp [*, mul_succ, add_comm _ (unpair p).fst]

theorem pow : Nat.Primrec (unpaired (· ^ ·)) :=
  (prec (const 1) (mul.comp (pair (right.comp right) left))).of_eq fun p => by
    simp; induction p.unpair.2 <;> simp [*, Nat.pow_succ]

end Primrec

end Nat

/-- A `Primcodable` type is, essentially, an `Encodable` type for which
the encode/decode functions are primitive recursive.
However, such a definition is circular.

Instead, we ask that the composition of `decode : ℕ → Option α` with
`encode : Option α → ℕ` is primitive recursive. Said composition is
the identity function, restricted to the image of `encode`.
Thus, in a way, the added requirement ensures that no predicates
can be smuggled in through a cunning choice of the subset of `ℕ` into
which the type is encoded. -/
class Primcodable (α : Type*) extends Encodable α where
  prim (α) : Nat.Primrec fun n => Encodable.encode (decode n)

namespace Primcodable

open Nat.Primrec

instance (priority := 10) ofDenumerable (α) [Denumerable α] : Primcodable α :=
  ⟨Nat.Primrec.succ.of_eq <| by simp⟩

/-- Builds a `Primcodable` instance from an equivalence to a `Primcodable` type. -/
@[instance_reducible]
def ofEquiv (α) {β} [Primcodable α] (e : β ≃ α) : Primcodable β :=
  { __ := Encodable.ofEquiv α e
    prim := (Primcodable.prim α).of_eq fun n => by
      rw [decode_ofEquiv]
      cases (@decode α _ n) <;>
        simp [encode_ofEquiv] }

instance empty : Primcodable Empty :=
  ⟨zero⟩

instance unit : Primcodable PUnit :=
  ⟨(casesOn1 1 zero).of_eq fun n => by cases n <;> simp⟩

instance option {α : Type*} [h : Primcodable α] : Primcodable (Option α) :=
  ⟨(casesOn1 1 ((casesOn1 0 (.comp .succ .succ)).comp (Primcodable.prim α))).of_eq fun n => by
    cases n with
      | zero => rfl
      | succ n =>
        rw [decode_option_succ]
        cases H : @decode α _ n <;> simp [H]⟩

instance bool : Primcodable Bool :=
  ⟨(casesOn1 1 (casesOn1 2 zero)).of_eq fun n => match n with
    | 0 => rfl
    | 1 => rfl
    | (n + 2) => by rw [decode_ge_two] <;> simp⟩

end Primcodable

/-- `Primrec f` means `f` is primitive recursive (after
  encoding its input and output as natural numbers). -/
def Primrec {α β} [Primcodable α] [Primcodable β] (f : α → β) : Prop :=
  Nat.Primrec fun n => encode ((@decode α _ n).map f)

namespace Primrec

variable {α : Type*} {β : Type*} {σ : Type*}
variable [Primcodable α] [Primcodable β] [Primcodable σ]

open Nat.Primrec

protected theorem encode : Primrec (@encode α _) :=
  (Primcodable.prim α).of_eq fun n => by cases @decode α _ n <;> rfl

protected theorem decode : Primrec (@decode α _) :=
  Nat.Primrec.succ.comp (Primcodable.prim α)

theorem dom_denumerable {α β} [Denumerable α] [Primcodable β] {f : α → β} :
    Primrec f ↔ Nat.Primrec fun n => encode (f (ofNat α n)) :=
  ⟨fun h => (pred.comp h).of_eq fun n => by simp, fun h =>
    (Nat.Primrec.succ.comp h).of_eq fun n => by simp⟩

theorem nat_iff {f : ℕ → ℕ} : Primrec f ↔ Nat.Primrec f :=
  dom_denumerable

theorem encdec : Primrec fun n => encode (@decode α _ n) :=
  nat_iff.2 (Primcodable.prim _)

theorem option_some : Primrec (@some α) :=
  ((casesOn1 0 (Nat.Primrec.succ.comp .succ)).comp (Primcodable.prim α)).of_eq fun n => by
    cases @decode α _ n <;> simp

theorem of_eq {f g : α → σ} (hf : Primrec f) (H : ∀ n, f n = g n) : Primrec g :=
  (funext H : f = g) ▸ hf

theorem const (x : σ) : Primrec fun _ : α => x :=
  ((casesOn1 0 (.const (encode x).succ)).comp (Primcodable.prim α)).of_eq fun n => by
    cases @decode α _ n <;> rfl

protected theorem id : Primrec (@id α) :=
  (Primcodable.prim α).of_eq <| by simp

theorem comp {f : β → σ} {g : α → β} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f (g a) :=
  ((casesOn1 0 (.comp hf (pred.comp hg))).comp (Primcodable.prim α)).of_eq fun n => by
    cases @decode α _ n <;> simp [encodek]

theorem succ : Primrec Nat.succ :=
  nat_iff.2 Nat.Primrec.succ

theorem pred : Primrec Nat.pred :=
  nat_iff.2 Nat.Primrec.pred

theorem encode_iff {f : α → σ} : (Primrec fun a => encode (f a)) ↔ Primrec f :=
  ⟨fun h => Nat.Primrec.of_eq h fun n => by cases @decode α _ n <;> rfl, Primrec.encode.comp⟩

theorem ofNat_iff {α β} [Denumerable α] [Primcodable β] {f : α → β} :
    Primrec f ↔ Primrec fun n => f (ofNat α n) :=
  dom_denumerable.trans <| nat_iff.symm.trans encode_iff

protected theorem ofNat (α) [Denumerable α] : Primrec (ofNat α) :=
  ofNat_iff.1 Primrec.id

theorem option_some_iff {f : α → σ} : (Primrec fun a => some (f a)) ↔ Primrec f :=
  ⟨fun h => encode_iff.1 <| pred.comp <| encode_iff.2 h, option_some.comp⟩

theorem of_equiv {β} {e : β ≃ α} :
    haveI := Primcodable.ofEquiv α e
    Primrec e :=
  letI : Primcodable β := Primcodable.ofEquiv α e
  encode_iff.1 Primrec.encode

theorem of_equiv_symm {β} {e : β ≃ α} :
    haveI := Primcodable.ofEquiv α e
    Primrec e.symm :=
  letI := Primcodable.ofEquiv α e
  encode_iff.1 (show Primrec fun a => encode (e (e.symm a)) by simp [Primrec.encode])

theorem of_equiv_iff {β} (e : β ≃ α) {f : σ → β} :
    haveI := Primcodable.ofEquiv α e
    (Primrec fun a => e (f a)) ↔ Primrec f :=
  letI := Primcodable.ofEquiv α e
  ⟨fun h => (of_equiv_symm.comp h).of_eq fun a => by simp, of_equiv.comp⟩

theorem of_equiv_symm_iff {β} (e : β ≃ α) {f : σ → α} :
    haveI := Primcodable.ofEquiv α e
    (Primrec fun a => e.symm (f a)) ↔ Primrec f :=
  letI := Primcodable.ofEquiv α e
  ⟨fun h => (of_equiv.comp h).of_eq fun a => by simp, of_equiv_symm.comp⟩

end Primrec

namespace Primcodable

open Nat.Primrec

instance prod {α β} [Primcodable α] [Primcodable β] : Primcodable (α × β) :=
  ⟨((casesOn' zero ((casesOn' zero .succ).comp (pair right ((Primcodable.prim β).comp left)))).comp
          (pair right ((Primcodable.prim α).comp left))).of_eq
      fun n => by
      simp only [Nat.unpaired, Nat.unpair_pair, decode_prod_val]
      cases @decode α _ n.unpair.1; · simp
      cases @decode β _ n.unpair.2 <;> simp⟩

end Primcodable

namespace Primrec

variable {α : Type*} [Primcodable α]

open Nat.Primrec

theorem fst {α β} [Primcodable α] [Primcodable β] : Primrec (@Prod.fst α β) :=
  ((casesOn' zero
            ((casesOn' zero (Nat.Primrec.succ.comp left)).comp
              (pair right ((Primcodable.prim β).comp left)))).comp
        (pair right ((Primcodable.prim α).comp left))).of_eq
    fun n => by
    simp only [Nat.unpaired, Nat.unpair_pair, decode_prod_val]
    cases @decode α _ n.unpair.1 <;> simp
    cases @decode β _ n.unpair.2 <;> simp

theorem snd {α β} [Primcodable α] [Primcodable β] : Primrec (@Prod.snd α β) :=
  ((casesOn' zero
            ((casesOn' zero (Nat.Primrec.succ.comp right)).comp
              (pair right ((Primcodable.prim β).comp left)))).comp
        (pair right ((Primcodable.prim α).comp left))).of_eq
    fun n => by
    simp only [Nat.unpaired, Nat.unpair_pair, decode_prod_val]
    cases @decode α _ n.unpair.1 <;> simp
    cases @decode β _ n.unpair.2 <;> simp

theorem pair {α β γ} [Primcodable α] [Primcodable β] [Primcodable γ] {f : α → β} {g : α → γ}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => (f a, g a) :=
  ((casesOn1 0
            (Nat.Primrec.succ.comp <|
              .pair (Nat.Primrec.pred.comp hf) (Nat.Primrec.pred.comp hg))).comp
        (Primcodable.prim α)).of_eq
    fun n => by cases @decode α _ n <;> simp [encodek]

theorem unpair : Primrec Nat.unpair :=
  (pair (nat_iff.2 .left) (nat_iff.2 .right)).of_eq fun n => by simp

theorem list_getElem?₁ : ∀ l : List α, Primrec (l[·]? : ℕ → Option α)
  | [] => dom_denumerable.2 zero
  | a :: l =>
    dom_denumerable.2 <|
      (casesOn1 (encode a).succ <| dom_denumerable.1 <| list_getElem?₁ l).of_eq fun n => by
        cases n <;> simp

end Primrec

/-- `Primrec₂ f` means `f` is a binary primitive recursive function.
  This is technically unnecessary since we can always curry all
  the arguments together, but there are enough natural two-arg
  functions that it is convenient to express this directly. -/
def Primrec₂ {α β σ} [Primcodable α] [Primcodable β] [Primcodable σ] (f : α → β → σ) :=
  Primrec fun p : α × β => f p.1 p.2

/-- `PrimrecPred p` means `p : α → Prop` is a
  primitive recursive predicate, which is to say that
  `decide ∘ p : α → Bool` is primitive recursive. -/
def PrimrecPred {α} [Primcodable α] (p : α → Prop) :=
  ∃ (_ : DecidablePred p), Primrec fun a => decide (p a)

/-- `PrimrecRel p` means `p : α → β → Prop` is a
  primitive recursive relation, which is to say that
  `decide ∘ p : α → β → Bool` is primitive recursive. -/
def PrimrecRel {α β} [Primcodable α] [Primcodable β] (s : α → β → Prop) :=
  PrimrecPred fun p : α × β => s p.1 p.2

namespace Primrec₂

variable {α : Type*} {β : Type*} {σ : Type*}
variable [Primcodable α] [Primcodable β] [Primcodable σ]

theorem mk {f : α → β → σ} (hf : Primrec fun p : α × β => f p.1 p.2) : Primrec₂ f := hf

theorem of_eq {f g : α → β → σ} (hg : Primrec₂ f) (H : ∀ a b, f a b = g a b) : Primrec₂ g :=
  (by funext a b; apply H : f = g) ▸ hg

theorem const (x : σ) : Primrec₂ fun (_ : α) (_ : β) => x :=
  Primrec.const _

protected theorem pair : Primrec₂ (@Prod.mk α β) :=
  Primrec.pair .fst .snd

theorem left : Primrec₂ fun (a : α) (_ : β) => a :=
  .fst

theorem right : Primrec₂ fun (_ : α) (b : β) => b :=
  .snd

theorem natPair : Primrec₂ Nat.pair := by simpa [Primrec₂, Primrec] using Nat.Primrec.succ

theorem unpaired {f : ℕ → ℕ → α} : Primrec (Nat.unpaired f) ↔ Primrec₂ f :=
  ⟨fun h => by simpa using! h.comp natPair, fun h => h.comp Primrec.unpair⟩

theorem unpaired' {f : ℕ → ℕ → ℕ} : Nat.Primrec (Nat.unpaired f) ↔ Primrec₂ f :=
  Primrec.nat_iff.symm.trans unpaired

theorem encode_iff {f : α → β → σ} : (Primrec₂ fun a b => encode (f a b)) ↔ Primrec₂ f :=
  Primrec.encode_iff

theorem option_some_iff {f : α → β → σ} : (Primrec₂ fun a b => some (f a b)) ↔ Primrec₂ f :=
  Primrec.option_some_iff

theorem ofNat_iff {α β σ} [Denumerable α] [Denumerable β] [Primcodable σ] {f : α → β → σ} :
    Primrec₂ f ↔ Primrec₂ fun m n : ℕ => f (ofNat α m) (ofNat β n) :=
  (Primrec.ofNat_iff.trans <| by simp).trans unpaired

theorem uncurry {f : α → β → σ} : Primrec (Function.uncurry f) ↔ Primrec₂ f := by
  rw [show Function.uncurry f = fun p : α × β => f p.1 p.2 from funext fun ⟨a, b⟩ => rfl]; rfl

theorem curry {f : α × β → σ} : Primrec₂ (Function.curry f) ↔ Primrec f := by
  rw [← uncurry, Function.uncurry_curry]

end Primrec₂

section Comp

variable {α : Type*} {β : Type*} {γ : Type*} {δ : Type*} {σ : Type*}
variable [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ] [Primcodable σ]

theorem Primrec.comp₂ {f : γ → σ} {g : α → β → γ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec₂ fun a b => f (g a b) :=
  hf.comp hg

theorem Primrec₂.comp {f : β → γ → σ} {g : α → β} {h : α → γ} (hf : Primrec₂ f) (hg : Primrec g)
    (hh : Primrec h) : Primrec fun a => f (g a) (h a) :=
  Primrec.comp hf (hg.pair hh)

theorem Primrec₂.comp₂ {f : γ → δ → σ} {g : α → β → γ} {h : α → β → δ} (hf : Primrec₂ f)
    (hg : Primrec₂ g) (hh : Primrec₂ h) : Primrec₂ fun a b => f (g a b) (h a b) :=
  hf.comp hg hh

protected lemma PrimrecPred.decide {p : α → Prop} [DecidablePred p] (hp : PrimrecPred p) :
    Primrec (fun a => decide (p a)) := by
  convert hp.choose_spec

lemma Primrec.primrecPred {p : α → Prop} [DecidablePred p]
    (hp : Primrec (fun a => decide (p a))) : PrimrecPred p :=
  ⟨inferInstance, hp⟩

lemma primrecPred_iff_primrec_decide {p : α → Prop} [DecidablePred p] :
    PrimrecPred p ↔ Primrec (fun a => decide (p a)) where
  mp := PrimrecPred.decide
  mpr := Primrec.primrecPred

theorem PrimrecPred.comp {p : β → Prop} {f : α → β} :
    (hp : PrimrecPred p) → (hf : Primrec f) → PrimrecPred fun a => p (f a)
  | ⟨_i, hp⟩, hf => hp.comp hf |>.primrecPred

protected lemma PrimrecRel.decide {R : α → β → Prop} [DecidableRel R] (hR : PrimrecRel R) :
    Primrec₂ (fun a b => decide (R a b)) :=
  PrimrecPred.decide hR

lemma Primrec₂.primrecRel {R : α → β → Prop} [DecidableRel R]
    (hp : Primrec₂ (fun a b => decide (R a b))) : PrimrecRel R :=
  Primrec.primrecPred hp

lemma primrecRel_iff_primrec_decide {R : α → β → Prop} [DecidableRel R] :
    PrimrecRel R ↔ Primrec₂ (fun a b => decide (R a b)) where
  mp := PrimrecRel.decide
  mpr := Primrec₂.primrecRel

theorem PrimrecRel.comp {R : β → γ → Prop} {f : α → β} {g : α → γ}
    (hR : PrimrecRel R) (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => R (f a) (g a) :=
  PrimrecPred.comp hR (hf.pair hg)

theorem PrimrecRel.comp₂ {R : γ → δ → Prop} {f : α → β → γ} {g : α → β → δ} :
    PrimrecRel R → Primrec₂ f → Primrec₂ g → PrimrecRel fun a b => R (f a b) (g a b) :=
  PrimrecRel.comp

end Comp

theorem PrimrecPred.of_eq {α} [Primcodable α] {p q : α → Prop}
    (hp : PrimrecPred p) (H : ∀ a, p a ↔ q a) : PrimrecPred q :=
  funext (fun a => propext (H a)) ▸ hp

theorem PrimrecRel.of_eq {α β} [Primcodable α] [Primcodable β] {r s : α → β → Prop}
    (hr : PrimrecRel r) (H : ∀ a b, r a b ↔ s a b) : PrimrecRel s :=
  funext₂ (fun a b => propext (H a b)) ▸ hr

namespace Primrec₂

variable {α : Type*} {β : Type*} {σ : Type*}
variable [Primcodable α] [Primcodable β] [Primcodable σ]

open Nat.Primrec

protected theorem swap {f : α → β → σ} (h : Primrec₂ f) : Primrec₂ (swap f) :=
  h.comp₂ Primrec₂.right Primrec₂.left

protected theorem _root_.PrimrecRel.swap {r : α → β → Prop} (h : PrimrecRel r) :
    PrimrecRel (swap r) :=
  h.comp₂ Primrec₂.right Primrec₂.left

theorem nat_iff {f : α → β → σ} : Primrec₂ f ↔ Nat.Primrec
    (.unpaired fun m n => encode <| (@decode α _ m).bind fun a => (@decode β _ n).map (f a)) := by
  have :
    ∀ (a : Option α) (b : Option β),
      Option.map (fun p : α × β => f p.1 p.2)
          (Option.bind a fun a : α => Option.map (Prod.mk a) b) =
        Option.bind a fun a => Option.map (f a) b := fun a b => by
          cases a <;> cases b <;> rfl
  simp [Primrec₂, Primrec, this]

theorem nat_iff' {f : α → β → σ} :
    Primrec₂ f ↔
      Primrec₂ fun m n : ℕ => (@decode α _ m).bind fun a => Option.map (f a) (@decode β _ n) :=
  nat_iff.trans <| unpaired'.trans encode_iff

end Primrec₂

namespace Primrec

variable {α : Type*} {β : Type*} {σ : Type*}
variable [Primcodable α] [Primcodable β] [Primcodable σ]

theorem to₂ {f : α × β → σ} (hf : Primrec f) : Primrec₂ fun a b => f (a, b) :=
  hf

lemma _root_.PrimrecPred.primrecRel {p : α × β → Prop} (hp : PrimrecPred p) :
    PrimrecRel fun a b => p (a, b) :=
  hp

theorem nat_rec {f : α → β} {g : α → ℕ × β → β} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec₂ fun a (n : ℕ) => n.rec (motive := fun _ => β) (f a) fun n IH => g a (n, IH) :=
  Primrec₂.nat_iff.2 <|
    ((Nat.Primrec.casesOn' .zero <|
              (Nat.Primrec.prec hf <|
                    .comp hg <|
                      Nat.Primrec.left.pair <|
                        (Nat.Primrec.left.comp .right).pair <|
                          Nat.Primrec.pred.comp <| Nat.Primrec.right.comp .right).comp <|
                Nat.Primrec.right.pair <| Nat.Primrec.right.comp Nat.Primrec.left).comp <|
          Nat.Primrec.id.pair <| (Primcodable.prim α).comp Nat.Primrec.left).of_eq
      fun n => by
      simp only [Nat.unpaired, id_eq, Nat.unpair_pair, decode_prod_val, decode_nat,
        Option.bind_some, Option.map_map, Option.map_some]
      rcases @decode α _ n.unpair.1 with - | a; · rfl
      simp only [Nat.pred_eq_sub_one, encode_some, Nat.succ_eq_add_one, encodek, Option.map_some,
        Option.bind_some, Option.map_map]
      induction n.unpair.2 <;> simp [*, encodek]

theorem nat_rec' {f : α → ℕ} {g : α → β} {h : α → ℕ × β → β}
    (hf : Primrec f) (hg : Primrec g) (hh : Primrec₂ h) :
    Primrec fun a => (f a).rec (motive := fun _ => β) (g a) fun n IH => h a (n, IH) :=
  (nat_rec hg hh).comp .id hf

theorem nat_rec₁ {f : ℕ → α → α} (a : α) (hf : Primrec₂ f) : Primrec (Nat.rec a f) :=
  nat_rec' .id (const a) <| comp₂ hf Primrec₂.right

theorem nat_casesOn' {f : α → β} {g : α → ℕ → β} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec₂ fun a (n : ℕ) => (n.casesOn (f a) (g a) : β) :=
  nat_rec hf <| hg.comp₂ Primrec₂.left <| comp₂ fst Primrec₂.right

theorem nat_casesOn {f : α → ℕ} {g : α → β} {h : α → ℕ → β} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec₂ h) : Primrec fun a => ((f a).casesOn (g a) (h a) : β) :=
  (nat_casesOn' hg hh).comp .id hf

theorem nat_casesOn₁ {f : ℕ → α} (a : α) (hf : Primrec f) :
    Primrec (fun (n : ℕ) => (n.casesOn a f : α)) :=
  nat_casesOn .id (const a) (comp₂ hf .right)

theorem nat_iterate {f : α → ℕ} {g : α → β} {h : α → β → β} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec₂ h) : Primrec fun a => (h a)^[f a] (g a) :=
  (nat_rec' hf hg (hh.comp₂ Primrec₂.left <| snd.comp₂ Primrec₂.right)).of_eq fun a => by
    induction f a <;> simp [*, -Function.iterate_succ, Function.iterate_succ']

theorem option_casesOn {o : α → Option β} {f : α → σ} {g : α → β → σ} (ho : Primrec o)
    (hf : Primrec f) (hg : Primrec₂ g) :
    @Primrec _ σ _ _ fun a => Option.casesOn (o a) (f a) (g a) :=
  encode_iff.1 <|
    (nat_casesOn (encode_iff.2 ho) (encode_iff.2 hf) <|
          pred.comp₂ <|
            Primrec₂.encode_iff.2 <|
              (Primrec₂.nat_iff'.1 hg).comp₂ ((@Primrec.encode α _).comp fst).to₂
                Primrec₂.right).of_eq
      fun a => by rcases o a with - | b <;> simp [encodek]

theorem option_bind {f : α → Option β} {g : α → β → Option σ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).bind (g a) :=
  (option_casesOn hf (const none) hg).of_eq fun a => by cases f a <;> rfl

theorem option_bind₁ {f : α → Option σ} (hf : Primrec f) : Primrec fun o => Option.bind o f :=
  option_bind .id (hf.comp snd).to₂

theorem option_map {f : α → Option β} {g : α → β → σ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).map (g a) :=
  (option_bind hf (option_some.comp₂ hg)).of_eq fun x => by cases f x <;> rfl

theorem option_map₁ {f : α → σ} (hf : Primrec f) : Primrec (Option.map f) :=
  option_map .id (hf.comp snd).to₂

theorem option_getD : Primrec₂ (@Option.getD α) :=
  Primrec.of_eq (option_casesOn Primrec₂.left Primrec₂.right .right) fun ⟨o, a⟩ => by
    cases o <;> rfl

theorem option_getD_default [Inhabited α] : Primrec (fun o : Option α => o.getD default) :=
  option_getD.comp .id (const default)

theorem option_isSome : Primrec (@Option.isSome α) :=
  (option_casesOn .id (const false) (const true).to₂).of_eq fun o => by cases o <;> rfl

theorem bind_decode_iff {f : α → β → Option σ} :
    (Primrec₂ fun a n => (@decode β _ n).bind (f a)) ↔ Primrec₂ f :=
  ⟨fun h => by simpa [encodek] using! h.comp fst ((@Primrec.encode β _).comp snd), fun h =>
    option_bind (Primrec.decode.comp snd) <| h.comp (fst.comp fst) snd⟩

theorem map_decode_iff {f : α → β → σ} :
    (Primrec₂ fun a n => (@decode β _ n).map (f a)) ↔ Primrec₂ f := by
  simp only [Option.map_eq_bind]
  exact bind_decode_iff.trans Primrec₂.option_some_iff

theorem nat_add : Primrec₂ ((· + ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.add

theorem nat_sub : Primrec₂ ((· - ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.sub

theorem nat_mul : Primrec₂ ((· * ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.mul

theorem cond {c : α → Bool} {f : α → σ} {g : α → σ} (hc : Primrec c) (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => bif (c a) then (f a) else (g a) :=
  (nat_casesOn (encode_iff.2 hc) hg (hf.comp fst).to₂).of_eq fun a => by cases c a <;> rfl

theorem ite {c : α → Prop} [DecidablePred c] {f : α → σ} {g : α → σ} (hc : PrimrecPred c)
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => if c a then f a else g a := by
  simpa [Bool.cond_decide] using cond hc.decide hf hg

theorem nat_le : PrimrecRel ((· ≤ ·) : ℕ → ℕ → Prop) :=
  Primrec₂.primrecRel ((nat_casesOn nat_sub (const true) (const false).to₂).of_eq fun p => by
    dsimp [swap]
    rcases e : p.1 - p.2 with - | n
    · simp [Nat.sub_eq_zero_iff_le.1 e]
    · simp [not_le.2 (Nat.lt_of_sub_eq_succ e)])

theorem nat_min : Primrec₂ (@min ℕ _) :=
  ite nat_le fst snd

theorem nat_max : Primrec₂ (@max ℕ _) :=
  ite (nat_le.comp fst snd) snd fst

theorem dom_bool (f : Bool → α) : Primrec f :=
  (cond .id (const (f true)) (const (f false))).of_eq fun b => by cases b <;> rfl

theorem dom_bool₂ (f : Bool → Bool → α) : Primrec₂ f :=
  (cond fst ((dom_bool (f true)).comp snd) ((dom_bool (f false)).comp snd)).of_eq fun ⟨a, b⟩ => by
    cases a <;> rfl

protected theorem not : Primrec not :=
  dom_bool _

protected theorem and : Primrec₂ and :=
  dom_bool₂ _

protected theorem or : Primrec₂ or :=
  dom_bool₂ _

protected theorem _root_.PrimrecPred.not {p : α → Prop} :
    (hp : PrimrecPred p) → PrimrecPred fun a => ¬p a
  | ⟨_, hp⟩ => Primrec.primrecPred <| Primrec.not.comp hp |>.of_eq <| by simp

protected theorem _root_.PrimrecPred.and {p q : α → Prop} :
    (hp : PrimrecPred p) → (hq : PrimrecPred q) → PrimrecPred fun a => p a ∧ q a
  | ⟨_, hp⟩, ⟨_, hq⟩ => Primrec.primrecPred <| Primrec.and.comp hp hq |>.of_eq <| by simp

protected theorem _root_.PrimrecPred.or {p q : α → Prop} :
    (hp : PrimrecPred p) → (hq : PrimrecPred q) → PrimrecPred fun a => p a ∨ q a
  | ⟨_, hp⟩, ⟨_, hq⟩ => Primrec.primrecPred <| Primrec.or.comp hp hq |>.of_eq <| by simp

protected theorem eq : PrimrecRel (@Eq α) :=
  have : PrimrecRel fun a b : ℕ => a = b :=
    (PrimrecPred.and nat_le nat_le.swap).of_eq fun a => by simp [le_antisymm_iff]
  (this.decide.comp₂ (Primrec.encode.comp₂ Primrec₂.left)
      (Primrec.encode.comp₂ Primrec₂.right)).primrecRel.of_eq
    fun _ _ => encode_injective.eq_iff

protected theorem beq [DecidableEq α] : Primrec₂ (@BEq.beq α _) := Primrec.eq.decide

theorem nat_lt : PrimrecRel ((· < ·) : ℕ → ℕ → Prop) :=
  (nat_le.comp snd fst).not.of_eq fun p => by simp

theorem option_guard {p : α → β → Prop} [DecidableRel p] (hp : PrimrecRel p) {f : α → β}
    (hf : Primrec f) : Primrec fun a => Option.guard (p a) (f a) :=
  ite (by simpa using hp.comp Primrec.id hf) (option_some_iff.2 hf) (const none)

theorem option_orElse : Primrec₂ ((· <|> ·) : Option α → Option α → Option α) :=
  (option_casesOn fst snd (fst.comp fst).to₂).of_eq fun ⟨o₁, o₂⟩ => by cases o₁ <;> cases o₂ <;> rfl

protected theorem decode₂ : Primrec (decode₂ α) :=
  option_bind .decode <|
    option_guard (Primrec.eq.comp₂ (by exact encode_iff.mpr snd) (by exact fst.comp fst)) snd

theorem list_findIdx₁ {p : α → β → Bool} (hp : Primrec₂ p) :
    ∀ l : List β, Primrec fun a => l.findIdx (p a)
| [] => const 0
| a :: l => (cond (hp.comp .id (const a)) (const 0) (succ.comp (list_findIdx₁ hp l))).of_eq fun n =>
  by simp [List.findIdx_cons]

theorem list_idxOf₁ [DecidableEq α] (l : List α) : Primrec fun a => l.idxOf a :=
  list_findIdx₁ (.swap .beq) l

theorem dom_finite [Finite α] (f : α → σ) : Primrec f :=
  let ⟨l, _, m⟩ := Finite.exists_univ_list α
  option_some_iff.1 <| by
    have := decidableEqOfEncodable α
    refine ((list_getElem?₁ (l.map f)).comp (list_idxOf₁ l)).of_eq fun a => ?_
    rw [List.getElem?_map, List.getElem?_idxOf (m a), Option.map_some]

/-- A function is `PrimrecBounded` if its size is bounded by a primitive recursive function -/
def PrimrecBounded (f : α → β) : Prop :=
  ∃ g : α → ℕ, Primrec g ∧ ∀ x, encode (f x) ≤ g x

theorem nat_findGreatest {f : α → ℕ} {p : α → ℕ → Prop} [DecidableRel p]
    (hf : Primrec f) (hp : PrimrecRel p) : Primrec fun x => (f x).findGreatest (p x) :=
  (nat_rec' (h := fun x nih => if p x (nih.1 + 1) then nih.1 + 1 else nih.2)
    hf (const 0) (ite (hp.comp fst (snd |> fst.comp |> succ.comp))
      (snd |> fst.comp |> succ.comp) (snd.comp snd))).of_eq fun x => by
        induction f x <;> simp [Nat.findGreatest_succ, *]

/-- To show a function `f : α → ℕ` is primitive recursive, it is enough to show that the function
  is bounded by a primitive recursive function and that its graph is primitive recursive -/
theorem of_graph {f : α → ℕ} (h₁ : PrimrecBounded f)
    (h₂ : PrimrecRel fun a b => f a = b) : Primrec f := by
  rcases h₁ with ⟨g, pg, hg : ∀ x, f x ≤ g x⟩
  refine (nat_findGreatest pg h₂).of_eq fun n => ?_
  exact (Nat.findGreatest_spec (P := fun b => f n = b) (hg n) rfl).symm

-- We show that division is primitive recursive by showing that the graph is
theorem nat_div : Primrec₂ ((· / ·) : ℕ → ℕ → ℕ) := by
  refine of_graph ⟨_, fst, fun p => Nat.div_le_self _ _⟩ ?_
  have : PrimrecRel fun (a : ℕ × ℕ) (b : ℕ) => (a.2 = 0 ∧ b = 0) ∨
      (0 < a.2 ∧ b * a.2 ≤ a.1 ∧ a.1 < (b + 1) * a.2) :=
    PrimrecPred.or
      (.and (const 0 |> Primrec.eq.comp (fst |> snd.comp)) (const 0 |> Primrec.eq.comp snd))
      (.and (nat_lt.comp (const 0) (fst |> snd.comp)) <|
          .and (nat_le.comp (nat_mul.comp snd (fst |> snd.comp)) (fst |> fst.comp))
          (nat_lt.comp (fst.comp fst) (nat_mul.comp (Primrec.succ.comp snd) (snd.comp fst))))
  refine this.of_eq ?_
  rintro ⟨a, k⟩ q
  if H : k = 0 then simp [H, eq_comm]
  else
    have : q * k ≤ a ∧ a < (q + 1) * k ↔ q = a / k := by
      rw [le_antisymm_iff, ← (@Nat.lt_succ_iff _ q), Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero H),
          Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero H)]
    simpa [H, zero_lt_iff, eq_comm (b := q)]

theorem nat_mod : Primrec₂ ((· % ·) : ℕ → ℕ → ℕ) :=
  (nat_sub.comp fst (nat_mul.comp snd nat_div)).to₂.of_eq fun m n => by
    apply Nat.sub_eq_of_eq_add
    simp [add_comm (m % n), Nat.div_add_mod]

theorem nat_bodd : Primrec Nat.bodd :=
  (Primrec.beq.comp (nat_mod.comp .id (const 2)) (const 1)).of_eq fun n => by
    cases H : n.bodd <;> simp [Nat.mod_two_of_bodd, H]

theorem nat_div2 : Primrec Nat.div2 :=
  (nat_div.comp .id (const 2)).of_eq fun n => n.div2_val.symm

theorem nat_double : Primrec (fun n : ℕ => 2 * n) :=
  nat_mul.comp (const _) Primrec.id

theorem nat_double_succ : Primrec (fun n : ℕ => 2 * n + 1) :=
  nat_double |> Primrec.succ.comp

end Primrec

namespace Primcodable

variable {α : Type*} {β : Type*}
variable [Primcodable α] [Primcodable β]

open Primrec

instance sum : Primcodable (α ⊕ β) :=
  ⟨Primrec.nat_iff.1 <|
      (encode_iff.2
            (cond nat_bodd
              (((@Primrec.decode β _).comp nat_div2).option_map <|
                to₂ <| nat_double_succ.comp (Primrec.encode.comp snd))
              (((@Primrec.decode α _).comp nat_div2).option_map <|
                to₂ <| nat_double.comp (Primrec.encode.comp snd)))).of_eq
        fun n =>
        show _ = encode (decodeSum n) by
          simp only [decodeSum]
          cases Nat.bodd n <;> simp
          · cases @decode α _ n.div2 <;> rfl
          · cases @decode β _ n.div2 <;> rfl⟩

end Primcodable

namespace Primrec

variable {α : Type*} {β : Type*} {γ : Type*} {σ : Type*}
variable [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]


theorem sumInl : Primrec (@Sum.inl α β) :=
  encode_iff.1 <| nat_double.comp Primrec.encode

theorem sumInr : Primrec (@Sum.inr α β) :=
  encode_iff.1 <| nat_double_succ.comp Primrec.encode

theorem sumCasesOn {f : α → β ⊕ γ} {g : α → β → σ} {h : α → γ → σ} (hf : Primrec f)
    (hg : Primrec₂ g) (hh : Primrec₂ h) : @Primrec _ σ _ _ fun a => Sum.casesOn (f a) (g a) (h a) :=
  option_some_iff.1 <|
    (cond (nat_bodd.comp <| encode_iff.2 hf)
          (option_map (Primrec.decode.comp <| nat_div2.comp <| encode_iff.2 hf) hh)
          (option_map (Primrec.decode.comp <| nat_div2.comp <| encode_iff.2 hf) hg)).of_eq
      fun a => by rcases f a with b | c <;> simp [Nat.div2_val, encodek]

end Primrec

namespace PrimrecRel

open PrimrecPred

variable {α β : Type*} {R : α → β → Prop} {b : β}

variable [Primcodable α] [Primcodable β]

protected theorem not (hf : PrimrecRel R) : PrimrecRel fun a b ↦ ¬ R a b := PrimrecPred.not hf

end PrimrecRel

namespace Primcodable

variable {α : Type*} [Primcodable α]

open Primrec

/-- A subtype of a primitive recursive predicate is `Primcodable`. -/
@[instance_reducible]
def subtype {p : α → Prop} [DecidablePred p] (hp : PrimrecPred p) : Primcodable (Subtype p) :=
  ⟨have : Primrec fun n => (@decode α _ n).bind fun a => Option.guard p a :=
    option_bind .decode (option_guard (hp.comp snd).primrecRel snd)
  nat_iff.1 <| (encode_iff.2 this).of_eq fun n =>
    show _ = encode ((@decode α _ n).bind fun _ => _) by
      rcases @decode α _ n with - | a; · rfl
      dsimp [Option.guard]
      by_cases h : p a <;> simp [h]; rfl⟩

instance fin {n} : Primcodable (Fin n) :=
  letI : Primcodable { i : ℕ // i < n } := subtype <| nat_lt.comp .id (const n)
  ofEquiv { i : ℕ // i < n } Fin.equivSubtype

example (n) : (fin (n := n)).toEncodable = Fin.encodable n := by
  with_reducible_and_instances rfl

section ULower

attribute [local instance] Encodable.decidableRangeEncode Encodable.decidableEqOfEncodable

theorem mem_range_encode : PrimrecPred (fun n => n ∈ Set.range (encode : α → ℕ)) :=
  have : PrimrecPred fun n => Encodable.decode₂ α n ≠ none :=
    .not
      (Primrec.eq.comp
        (.option_bind .decode
          (.ite (by simpa using Primrec.eq.comp (Primrec.encode.comp .snd) .fst)
            (Primrec.option_some.comp .snd) (.const _)))
        (.const _))
  this.of_eq fun _ => decode₂_ne_none_iff

instance ulower : Primcodable (ULower α) :=
  fast_instance% Primcodable.subtype mem_range_encode

end ULower


end Primcodable

namespace Primrec

variable {α : Type*} {β : Type*}
variable [Primcodable α] [Primcodable β]

theorem subtype_val {p : α → Prop} [DecidablePred p] {hp : PrimrecPred p} :
    haveI := Primcodable.subtype hp
    Primrec (@Subtype.val α p) := by
  let := Primcodable.subtype hp
  refine (Primcodable.prim (Subtype p)).of_eq fun n => ?_
  rcases @decode (Subtype p) _ n with (_ | ⟨a, h⟩) <;> rfl

theorem subtype_val_iff {p : β → Prop} [DecidablePred p] {hp : PrimrecPred p} {f : α → Subtype p} :
    haveI := Primcodable.subtype hp
    (Primrec fun a => (f a).1) ↔ Primrec f := by
  let := Primcodable.subtype hp
  refine ⟨fun h => ?_, fun hf => subtype_val.comp hf⟩
  refine Nat.Primrec.of_eq h fun n => ?_
  rcases @decode α _ n with - | a; · rfl
  simp; rfl

theorem subtype_mk {p : β → Prop} [DecidablePred p] {hp : PrimrecPred p} {f : α → β}
    {h : ∀ a, p (f a)} (hf : Primrec f) :
    haveI := Primcodable.subtype hp
    Primrec fun a => @Subtype.mk β p (f a) (h a) :=
  subtype_val_iff.1 hf

theorem option_get {f : α → Option β} {h : ∀ a, (f a).isSome} :
    Primrec f → Primrec fun a => (f a).get (h a) := by
  intro hf
  refine (Nat.Primrec.pred.comp hf).of_eq fun n => ?_
  generalize hx : @decode α _ n = x
  cases x <;> simp

theorem ulower_down : Primrec (ULower.down : α → ULower α) :=
  letI : ∀ a, Decidable (a ∈ Set.range (encode : α → ℕ)) := decidableRangeEncode _
  subtype_mk .encode (hp := Primcodable.mem_range_encode)

theorem ulower_up : Primrec (ULower.up : ULower α → α) :=
  letI : ∀ a, Decidable (a ∈ Set.range (encode : α → ℕ)) := decidableRangeEncode _
  option_get (Primrec.decode₂.comp (subtype_val (hp := Primcodable.mem_range_encode)))

theorem fin_val_iff {n} {f : α → Fin n} : (Primrec fun a => (f a).1) ↔ Primrec f := by
  let : Primcodable { a // a < n } := Primcodable.subtype (nat_lt.comp .id (const _))
  exact (Iff.trans (by rfl) subtype_val_iff).trans (of_equiv_iff _)

theorem fin_val {n} : Primrec (fun (i : Fin n) => (i : ℕ)) :=
  fin_val_iff.2 .id

theorem fin_succ {n} : Primrec (@Fin.succ n) :=
  fin_val_iff.1 <| by simp [succ.comp fin_val]

end Primrec

end
section
/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/


/-!
# Primitive recursive functions on Lists

The primitive recursive functions are defined in `Mathlib.Computability.Primrec.Basic`.
This file contains definitions and theorems about primitive recursive functions that
relate to operation on lists.

## References

* [Mario Carneiro, *Formalizing computability theory via partial recursive functions*][carneiro2019]
-/


open List (Vector)
open Denumerable Encodable Function


section

variable {α : Type*} {β : Type*} {σ : Type*}
variable [Primcodable α] [Primcodable β] [Primcodable σ]
variable (H : Nat.Primrec fun n => Encodable.encode (@decode (List β) _ n))

open Primrec

set_option backward.privateInPublic true in
@[instance_reducible]
private def prim : Primcodable (List β) := ⟨H⟩

private theorem list_casesOn' {f : α → List β} {g : α → σ} {h : α → β × List β → σ}
    (hf : haveI := prim H; Primrec f) (hg : Primrec g) (hh : haveI := prim H; Primrec₂ h) :
    @Primrec _ σ _ _ fun a => List.casesOn (f a) (g a) fun b l => h a (b, l) :=
  letI := prim H
  have :
    @Primrec _ (Option σ) _ _ fun a =>
      (@decode (Option (β × List β)) _ (encode (f a))).map fun o => Option.casesOn o (g a) (h a) :=
    ((@map_decode_iff _ (Option (β × List β)) _ _ _ _ _).2 <|
      to₂ <|
        option_casesOn snd (hg.comp fst) (hh.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right)).comp
      .id (encode_iff.2 hf)
  option_some_iff.1 <| this.of_eq fun a => by rcases f a with - | ⟨b, l⟩ <;> simp [encodek]

set_option backward.privateInPublic true in
private theorem list_foldl' {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : haveI := prim H; Primrec f) (hg : Primrec g) (hh : haveI := prim H; Primrec₂ h) :
    Primrec fun a => (f a).foldl (fun s b => h a (s, b)) (g a) := by
  let := prim H
  let G (a : α) (IH : σ × List β) : σ × List β := List.casesOn IH.2 IH fun b l => (h a (IH.1, b), l)
  have hG : Primrec₂ G := list_casesOn' H (snd.comp snd) snd <|
    to₂ <|
    pair (hh.comp (fst.comp fst) <| pair ((fst.comp snd).comp fst) (fst.comp snd))
      (snd.comp snd)
  let F := fun (a : α) (n : ℕ) => (G a)^[n] (g a, f a)
  have hF : Primrec fun a => (F a (encode (f a))).1 :=
    (fst.comp <|
      nat_iterate (encode_iff.2 hf) (pair hg hf)
      hG)
  suffices ∀ a n, F a n = (((f a).take n).foldl (fun s b => h a (s, b)) (g a), (f a).drop n) by
    refine hF.of_eq fun a => ?_
    rw [this, List.take_of_length_le (length_le_encode _)]
  introv
  dsimp only [F]
  generalize f a = l
  generalize g a = x
  induction n generalizing l x with
  | zero => rfl
  | succ n IH =>
    simp only [iterate_succ, comp_apply]
    rcases l with - | ⟨b, l⟩ <;> simp [G, IH]

set_option backward.privateInPublic true in
private theorem list_cons' : (haveI := prim H; Primrec₂ (@List.cons β)) :=
  letI := prim H
  encode_iff.1 (succ.comp <| Primrec₂.natPair.comp (encode_iff.2 fst) (encode_iff.2 snd))

set_option backward.privateInPublic true in
private theorem list_reverse' :
    haveI := prim H
    Primrec (@List.reverse β) :=
  letI := prim H
  (list_foldl' H .id (const []) <| to₂ <| ((list_cons' H).comp snd fst).comp snd).of_eq
    (suffices ∀ l r, List.foldl (fun (s : List β) (b : β) => b :: s) r l = List.reverseAux l r from
      fun l => this l []
    fun l => by induction l <;> simp [*, List.reverseAux])

end

namespace Primcodable

variable {α : Type*}
variable [Primcodable α]

open Primrec

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
instance list : Primcodable (List α) :=
  ⟨letI H := Primcodable.prim (List ℕ)
    have : Primrec₂ fun (a : α) (o : Option (List ℕ)) => o.map (List.cons (encode a)) :=
      option_map snd <| (list_cons' H).comp ((@Primrec.encode α _).comp (fst.comp fst)) snd
    have :
      Primrec fun n =>
        (ofNat (List ℕ) n).reverse.foldl
          (fun o m => (@decode α _ m).bind fun a => o.map (List.cons (encode a))) (some []) :=
      list_foldl' H ((list_reverse' H).comp (.ofNat (List ℕ))) (const (some []))
        (Primrec.comp₂ (bind_decode_iff.2 <| .swap this) Primrec₂.right)
    nat_iff.1 <|
      (encode_iff.2 this).of_eq fun n => by
        rw [List.foldl_reverse]
        apply Nat.case_strong_induction_on n; · simp
        intro n IH
        simp only [list_ofNat_succ, ofNat_nat, List.foldr_cons, decode_list_succ, Option.map_eq_map]
        rcases @decode α _ n.unpair.1 with - | a; · rfl
        simp only [Option.bind_some, Option.map_some]
        suffices ∀ (o : Option (List ℕ)) (p), encode o = encode p →
            encode (Option.map (List.cons (encode a)) o) = encode (Option.map (List.cons a) p) from
          this _ _ (IH _ (Nat.unpair_right_le n))
        intro o p IH
        cases o <;> cases p
        · rfl
        · injection IH
        · injection IH
        · congrm (Nat.pair (encode a) $(Nat.succ.inj IH)).succ.succ⟩
end Primcodable

namespace Primrec

variable {α : Type*} {β : Type*} {σ : Type*}
variable [Primcodable α] [Primcodable β] [Primcodable σ]

theorem list_cons : Primrec₂ (@List.cons α) :=
  list_cons' (Primcodable.prim _)

theorem list_casesOn {f : α → List β} {g : α → σ} {h : α → β × List β → σ} :
    Primrec f →
      Primrec g →
        Primrec₂ h → @Primrec _ σ _ _ fun a => List.casesOn (f a) (g a) fun b l => h a (b, l) :=
  list_casesOn' (Primcodable.prim _)

theorem list_foldl {f : α → List β} {g : α → σ} {h : α → σ × β → σ} :
    Primrec f →
      Primrec g → Primrec₂ h → Primrec fun a => (f a).foldl (fun s b => h a (s, b)) (g a) :=
  list_foldl' (Primcodable.prim _)

theorem list_reverse : Primrec (@List.reverse α) :=
  list_reverse' (Primcodable.prim _)

theorem list_foldr {f : α → List β} {g : α → σ} {h : α → β × σ → σ} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec₂ h) :
    Primrec fun a => (f a).foldr (fun b s => h a (b, s)) (g a) :=
  (list_foldl (list_reverse.comp hf) hg <| to₂ <| hh.comp fst <| (pair snd fst).comp snd).of_eq
    fun a => by simp [List.foldl_reverse]

theorem list_head? : Primrec (@List.head? α) :=
  (list_casesOn .id (const none) (option_some_iff.2 <| fst.comp snd).to₂).of_eq fun l => by
    cases l <;> rfl

theorem list_headI [Inhabited α] : Primrec (@List.headI α _) :=
  (option_getD_default.comp list_head?).of_eq fun l => l.head!_eq_head?_getD.symm

theorem list_tail : Primrec (@List.tail α) :=
  (list_casesOn .id (const []) (snd.comp snd).to₂).of_eq fun l => by cases l <;> rfl

theorem list_rec {f : α → List β} {g : α → σ} {h : α → β × List β × σ → σ} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec₂ h) :
    @Primrec _ σ _ _ fun a => List.recOn (f a) (g a) fun b l IH => h a (b, l, IH) :=
  let F (a : α) := (f a).foldr (fun (b : β) (s : List β × σ) => (b :: s.1, h a (b, s))) ([], g a)
  have : Primrec F :=
    list_foldr hf (pair (const []) hg) <|
      to₂ <| pair ((list_cons.comp fst (fst.comp snd)).comp snd) hh
  (snd.comp this).of_eq fun a => by
    suffices F a = (f a, List.recOn (f a) (g a) fun b l IH => h a (b, l, IH)) by rw [this]
    dsimp [F]
    induction f a <;> simp [*]

theorem list_getElem? : Primrec₂ ((·[·]? : List α → ℕ → Option α)) :=
  let F (l : List α) (n : ℕ) :=
    l.foldl
      (fun (s : ℕ ⊕ α) (a : α) =>
        Sum.casesOn s (@Nat.casesOn (fun _ => ℕ ⊕ α) · (Sum.inr a) Sum.inl) Sum.inr)
      (Sum.inl n)
  have hF : Primrec₂ F :=
    (list_foldl fst (sumInl.comp snd)
      ((sumCasesOn fst (nat_casesOn snd (sumInr.comp <| snd.comp fst) (sumInl.comp snd).to₂).to₂
              (sumInr.comp snd).to₂).comp
          snd).to₂).to₂
  have :
    @Primrec _ (Option α) _ _ fun p : List α × ℕ => Sum.casesOn (F p.1 p.2) (fun _ => none) some :=
    sumCasesOn hF (const none).to₂ (option_some.comp snd).to₂
  this.to₂.of_eq fun l n => by
    dsimp; symm
    induction l generalizing n with
    | nil => rfl
    | cons a l IH =>
      rcases n with - | n
      · dsimp [F]
        clear IH
        induction l <;> simp_all
      · simpa using! IH ..

theorem list_getD (d : α) : Primrec₂ fun l n => List.getD l n d := by
  simp only [List.getD_eq_getElem?_getD]
  exact option_getD.comp₂ list_getElem? (const _)

theorem list_getI [Inhabited α] : Primrec₂ (@List.getI α _) :=
  list_getD _

theorem list_append : Primrec₂ ((· ++ ·) : List α → List α → List α) :=
  (list_foldr fst snd <| to₂ <| comp (@list_cons α _) snd).to₂.of_eq fun l₁ l₂ => by
    induction l₁ <;> simp [*]

theorem list_concat : Primrec₂ fun l (a : α) => l ++ [a] :=
  list_append.comp fst (list_cons.comp snd (const []))

theorem list_map {f : α → List β} {g : α → β → σ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).map (g a) :=
  (list_foldr hf (const []) <|
        to₂ <| list_cons.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).of_eq
    fun a => by induction f a <;> simp [*]

theorem list_range : Primrec List.range :=
  (nat_rec' .id (const []) ((list_concat.comp snd fst).comp snd).to₂).of_eq fun n => by
    simp; induction n <;> simp [*, List.range_succ]

theorem list_flatten : Primrec (@List.flatten α) :=
  (list_foldr .id (const []) <| to₂ <| comp (@list_append α _) snd).of_eq fun l => by
    dsimp; induction l <;> simp [*]

theorem list_flatMap {f : α → List β} {g : α → β → List σ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).flatMap (g a)) := list_flatten.comp (list_map hf hg)

theorem optionToList : Primrec (Option.toList : Option α → List α) :=
  (option_casesOn Primrec.id (const [])
    ((list_cons.comp Primrec.id (const [])).comp₂ Primrec₂.right)).of_eq
  (fun o => by rcases o <;> simp)

theorem listFilterMap {f : α → List β} {g : α → β → Option σ}
    (hf : Primrec f) (hg : Primrec₂ g) : Primrec fun a => (f a).filterMap (g a) :=
  (list_flatMap hf (comp₂ optionToList hg)).of_eq
    fun _ ↦ Eq.symm <| List.filterMap_eq_flatMap_toList _ _

variable {p : α → Prop} [DecidablePred p]

theorem list_length : Primrec (@List.length α) :=
  (list_foldr (@Primrec.id (List α) _) (const 0) <| to₂ (succ.comp <| snd.comp snd).to₂).of_eq
    fun l => by dsimp; induction l <;> simp [*]

/-- Filtering a list for elements that satisfy a decidable predicate is primitive recursive. -/
theorem listFilter (hf : PrimrecPred p) : Primrec fun L ↦ List.filter (p ·) L := by
  rw [← List.filterMap_eq_filter]
  apply listFilterMap .id
  simp only [Primrec₂, Option.guard, decide_eq_true_eq]
  exact ite (hf.comp snd) (option_some_iff.mpr snd) (const none)

theorem list_findIdx {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec fun a => (f a).findIdx (p a) :=
  (list_foldr hf (const 0) <|
        to₂ <| cond (hp.comp fst <| fst.comp snd) (const 0) (succ.comp <| snd.comp snd)).of_eq
    fun a => by dsimp; induction f a <;> simp_all [List.findIdx_cons, Bool.cond_eq_ite]

theorem list_idxOf [DecidableEq α] : Primrec₂ (@List.idxOf α _) :=
  to₂ <| list_findIdx snd <| Primrec.beq.comp₂ snd.to₂ (fst.comp fst).to₂

theorem nat_strong_rec (f : α → ℕ → σ) {g : α → List σ → Option σ} (hg : Primrec₂ g)
    (H : ∀ a n, g a ((List.range n).map (f a)) = some (f a n)) : Primrec₂ f :=
  suffices Primrec₂ fun a n => (List.range n).map (f a) from
    Primrec₂.option_some_iff.1 <|
      (list_getElem?.comp (this.comp fst (succ.comp snd)) snd).to₂.of_eq fun a n => by
        simp
  Primrec₂.option_some_iff.1 <|
    (nat_rec (const (some []))
          (to₂ <|
            option_bind (snd.comp snd) <|
              to₂ <|
                option_map (hg.comp (fst.comp fst) snd)
                  (to₂ <| list_concat.comp (snd.comp fst) snd))).of_eq
      fun a n => by
      induction n with
      | zero => rfl
      | succ n IH => simp [IH, H, List.range_succ]

theorem listLookup [DecidableEq α] : Primrec₂ (List.lookup : α → List (α × β) → Option β) :=
  (to₂ <| list_rec snd (const none) <|
    to₂ <|
      cond (Primrec.beq.comp (fst.comp fst) (fst.comp <| fst.comp snd))
        (option_some.comp <| snd.comp <| fst.comp snd)
        (snd.comp <| snd.comp snd)).of_eq
  fun a ps => by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    unfold List.lookup
    cases ha : a == p.1 <;> simp_all [Bool.cond_eq_ite, beq_iff_eq]

theorem nat_omega_rec' (f : β → σ) {m : β → ℕ} {l : β → List β} {g : β → List σ → Option σ}
    (hm : Primrec m) (hl : Primrec l) (hg : Primrec₂ g)
    (Ord : ∀ b, ∀ b' ∈ l b, m b' < m b)
    (H : ∀ b, g b ((l b).map f) = some (f b)) : Primrec f := by
  have : DecidableEq β := Encodable.decidableEqOfEncodable β
  let mapGraph (M : List (β × σ)) (bs : List β) : List σ := bs.flatMap (Option.toList <| M.lookup ·)
  let bindList (b : β) : ℕ → List β := fun n ↦ n.rec [b] fun _ bs ↦ bs.flatMap l
  let graph (b : β) : ℕ → List (β × σ) := fun i ↦ i.rec [] fun i ih ↦
    (bindList b (m b - i)).filterMap fun b' ↦ (g b' <| mapGraph ih (l b')).map (b', ·)
  have mapGraph_primrec : Primrec₂ mapGraph :=
    to₂ <| list_flatMap snd <| optionToList.comp₂ <| listLookup.comp₂ .right (fst.comp₂ .left)
  have bindList_primrec : Primrec₂ (bindList) :=
    nat_rec' snd
      (list_cons.comp fst (const []))
      (to₂ <| list_flatMap (snd.comp snd) (hl.comp₂ .right))
  have graph_primrec : Primrec₂ (graph) :=
    to₂ <| nat_rec' snd (const []) <|
      to₂ <| listFilterMap
        (bindList_primrec.comp
          (fst.comp fst)
          (nat_sub.comp (hm.comp <| fst.comp fst) (fst.comp snd))) <|
            to₂ <| option_map
              (hg.comp snd (mapGraph_primrec.comp (snd.comp <| snd.comp fst) (hl.comp snd)))
              (Primrec₂.pair.comp₂ (snd.comp₂ .left) .right)
  have : Primrec (fun b => (graph b (m b + 1))[0]?.map Prod.snd) :=
    option_map (list_getElem?.comp (graph_primrec.comp Primrec.id (succ.comp hm)) (const 0))
      (snd.comp₂ Primrec₂.right)
  exact option_some_iff.mp <| this.of_eq <| fun b ↦ by
    have graph_eq_map_bindList (i : ℕ) (hi : i ≤ m b + 1) :
        graph b i = (bindList b (m b + 1 - i)).map fun x ↦ (x, f x) := by
      have bindList_eq_nil : bindList b (m b + 1) = [] :=
        have bindList_m_lt (k : ℕ) : ∀ b' ∈ bindList b k, m b' < m b + 1 - k := by
          induction k with
          | zero => simp [bindList]
          | succ k ih => grind
        List.eq_nil_iff_forall_not_mem.mpr
          (by intro b' ha'; by_contra; simpa using bindList_m_lt (m b + 1) b' ha')
      have mapGraph_graph {bs bs' : List β} (has : bs' ⊆ bs) :
          mapGraph (bs.map <| fun x => (x, f x)) bs' = bs'.map f := by
        induction bs' with
        | nil => simp [mapGraph]
        | cons b bs' ih =>
          have : b ∈ bs ∧ bs' ⊆ bs := by simpa using has
          rcases this with ⟨ha, has'⟩
          simpa [mapGraph, List.lookup_graph f ha] using ih has'
      have graph_succ : ∀ i, graph b (i + 1) =
        (bindList b (m b - i)).filterMap fun b' =>
          (g b' <| mapGraph (graph b i) (l b')).map (b', ·) := fun _ => rfl
      have bindList_succ : ∀ i, bindList b (i + 1) = (bindList b i).flatMap l := fun _ => rfl
      induction i with
      | zero => symm; simpa [graph] using bindList_eq_nil
      | succ i ih =>
        simp only [graph_succ, ih (Nat.le_of_lt hi), Nat.succ_sub (Nat.le_of_lt_succ hi),
          Nat.succ_eq_add_one, bindList_succ, Nat.reduceSubDiff]
        apply List.filterMap_eq_map_iff_forall_eq_some.mpr
        intro b' ha'; simp only [Option.map_eq_some_iff, Prod.mk.injEq, true_and, exists_eq_right]
        rw [mapGraph_graph]
        · exact H b'
        · exact (List.infix_flatMap_of_mem ha' l).subset
    simp [graph_eq_map_bindList (m b + 1) (Nat.le_refl _), bindList]

theorem nat_omega_rec (f : α → β → σ) {m : α → β → ℕ}
    {l : α → β → List β} {g : α → β × List σ → Option σ}
    (hm : Primrec₂ m) (hl : Primrec₂ l) (hg : Primrec₂ g)
    (Ord : ∀ a b, ∀ b' ∈ l a b, m a b' < m a b)
    (H : ∀ a b, g a (b, (l a b).map (f a)) = some (f a b)) : Primrec₂ f :=
  Primrec₂.uncurry.mp <|
    nat_omega_rec' (Function.uncurry f)
      (Primrec₂.uncurry.mpr hm)
      (list_map (hl.comp fst snd) (Primrec₂.pair.comp₂ (fst.comp₂ .left) .right))
      (hg.comp₂ (fst.comp₂ .left) (Primrec₂.pair.comp₂ (snd.comp₂ .left) .right))
      (by simpa using! Ord) (by simpa [Function.comp] using! H)

/-- `List.drop` is primitive recursive. -/
theorem list_drop : Primrec₂ (List.drop : ℕ → List α → List α) :=
  (nat_iterate fst snd (list_tail.comp₂ .right)).to₂.of_eq fun n l => l.tail_iterate n

/-- `List.take` is primitive recursive. -/
theorem list_take : Primrec₂ (List.take : ℕ → List α → List α) :=
  (list_reverse.comp (list_drop.comp (nat_sub.comp (list_length.comp snd) fst)
    (list_reverse.comp snd))).of_eq fun ⟨n, l⟩ => by
    rw [← List.reverse_reverse (l.take n), List.reverse_take]

/-- `List.takeWhile` is primitive recursive. -/
theorem list_takeWhile {p : α → Bool} (hp : Primrec p) : Primrec (List.takeWhile p) :=
  (list_take.comp (list_findIdx Primrec.id (Primrec.not.comp (hp.comp snd)).to₂)
    Primrec.id).of_eq fun _ => List.takeWhile_eq_take_findIdx_not.symm

/-- `List.dropWhile` is primitive recursive. -/
theorem list_dropWhile {p : α → Bool} (hp : Primrec p) : Primrec (List.dropWhile p) :=
  (list_drop.comp (list_findIdx Primrec.id (Primrec.not.comp (hp.comp snd)).to₂)
    Primrec.id).of_eq fun _ => List.dropWhile_eq_drop_findIdx_not.symm

/-- `List.modifyHead` with a function depending on external data is primitive recursive. -/
theorem list_modifyHead' {g : β → α → α} (hg : Primrec₂ g) :
    Primrec₂ fun (l : List α) (b : β) => l.modifyHead (g b) :=
  (list_casesOn fst (const [])
    (list_cons.comp (hg.comp (snd.comp fst) (fst.comp snd)) (snd.comp snd)).to₂).to₂.of_eq
    fun l b => by cases l <;> rfl

/-- `List.modifyHead` by a primitive recursive function is primitive recursive. -/
theorem list_modifyHead {f : α → α} (hf : Primrec f) : Primrec (List.modifyHead f) :=
  (list_modifyHead' (hf.comp snd).to₂).comp Primrec.id (const ())

/-- `List.modify` with a function depending on external data is primitive recursive. -/
theorem list_modify' {g : β → α → α} (hg : Primrec₂ g) :
    Primrec₂ fun (l : List α) (p : ℕ × β) => l.modify p.1 (g p.2) :=
  -- l.modify n (g b) = l.take n ++ (l.drop n).modifyHead (g b)
  (list_append.comp
    (list_take.comp (fst.comp snd) fst)
    ((list_modifyHead' hg).comp (list_drop.comp (fst.comp snd) fst) (snd.comp snd))).to₂.of_eq
  fun l ⟨n, b⟩ => (List.modify_eq_take_drop (g b) l n).symm

/-- `List.modify` by a primitive recursive function is primitive recursive. -/
theorem list_modify {f : α → α} (hf : Primrec f) :
    Primrec₂ fun (l : List α) (n : ℕ) => l.modify n f :=
  ((list_modify' (hf.comp snd).to₂).comp fst (pair snd (const ()))).to₂

/-- `List.set` is primitive recursive. -/
theorem list_set : Primrec₂ fun (l : List α) (p : ℕ × α) => l.set p.1 p.2 :=
  (list_modify' fst.to₂).of_eq fun l ⟨n, v⟩ => (List.set_eq_modify v n l).symm

end Primrec

namespace PrimrecPred

open List Primrec

variable {α : Type*} {p : α → Prop} {L : List α}

variable [Primcodable α]

/-- Checking if any element of a list satisfies a decidable predicate is primitive recursive. -/
theorem exists_mem_list : (hf : PrimrecPred p) → PrimrecPred fun L : List α ↦ ∃ a ∈ L, p a
  | ⟨_, hf⟩ => .of_eq
      (.not <| Primrec.eq.comp (list_length.comp <| listFilter hf.primrecPred) (const 0)) <| by simp

/-- Checking if every element of a list satisfies a decidable predicate is primitive recursive. -/
theorem forall_mem_list : (hf : PrimrecPred p) → PrimrecPred fun L : List α ↦ ∀ a ∈ L, p a
  | ⟨_, hf⟩ => .of_eq
      (Primrec.eq.comp (list_length.comp <| listFilter hf.primrecPred) (list_length)) <| by simp

variable {p : ℕ → Prop}

/-- Bounded existential quantifiers are primitive recursive. -/
theorem exists_lt (hf : PrimrecPred p) : PrimrecPred fun n ↦ ∃ x < n, p x :=
  of_eq (hf.exists_mem_list.comp list_range) (by simp)

/-- Bounded universal quantifiers are primitive recursive. -/
theorem forall_lt (hf : PrimrecPred p) : PrimrecPred fun n ↦ ∀ x < n, p x :=
  of_eq (hf.forall_mem_list.comp list_range) (by simp)

/-- A helper lemma for proofs about bounded quantifiers on decidable relations. -/
theorem listFilter_listRange {R : ℕ → ℕ → Prop} (s : ℕ) [DecidableRel R] (hf : PrimrecRel R) :
    Primrec fun n ↦ (range s).filter (fun y ↦ R y n) := by
  simp only [← filterMap_eq_filter]
  refine listFilterMap (.const (range s)) ?_
  refine ite (Primrec.eq.comp ?_ (const true)) (option_some_iff.mpr snd) (.const Option.none)
  exact hf.decide.comp snd fst

end PrimrecPred

namespace PrimrecRel

open Primrec List PrimrecPred

variable {α β : Type*} {R : α → β → Prop} {L : List α} {b : β}

variable [Primcodable α] [Primcodable β]

/-- If `R a b` is decidable, then given `L : List α` and `b : β`, it is primitive recursive
to filter `L` for elements `a` with `R a b` -/
theorem listFilter (hf : PrimrecRel R) [DecidableRel R] :
    Primrec₂ fun (L : List α) b ↦ L.filter (fun a ↦ R a b) := by
  simp only [← List.filterMap_eq_filter]
  refine listFilterMap fst (Primrec.ite ?_ ?_ (Primrec.const Option.none))
  · exact Primrec.eq.comp (hf.decide.comp snd (snd.comp fst)) (.const true)
  · exact option_some.comp snd

/-- If `R a b` is decidable, then given `L : List α` and `b : β`, `g L b ↔ ∃ a L, R a b`
is a primitive recursive relation. -/
theorem exists_mem_list (hf : PrimrecRel R) : PrimrecRel fun (L : List α) b ↦ ∃ a ∈ L, R a b := by
  classical
  have h (L) (b) : (List.filter (R · b) L).length ≠ 0 ↔ ∃ a ∈ L, R a b := by simp
  refine .of_eq (.not ?_) h
  exact Primrec.eq.comp (list_length.comp hf.listFilter) (const 0)

/-- If `R a b` is decidable, then given `L : List α` and `b : β`, `g L b ↔ ∀ a L, R a b`
is a primitive recursive relation. -/
theorem forall_mem_list (hf : PrimrecRel R) : PrimrecRel fun (L : List α) b ↦ ∀ a ∈ L, R a b := by
  classical
  have h (L) (b) : (List.filter (R · b) L).length = L.length ↔ ∀ a ∈ L, R a b := by simp
  apply PrimrecRel.of_eq ?_ h
  exact (Primrec.eq.comp (list_length.comp <| PrimrecRel.listFilter hf) (.comp list_length fst))

variable {R : ℕ → ℕ → Prop}

/-- If `R a b` is decidable, then for any fixed `n` and `y`, `g n y ↔ ∃ x < n, R x y` is a
primitive recursive relation. -/
theorem exists_lt (hf : PrimrecRel R) : PrimrecRel fun n y ↦ ∃ x < n, R x y :=
  (hf.exists_mem_list.comp (list_range.comp fst) snd).of_eq (by simp)

/-- If `R a b` is decidable, then for any fixed `n` and `y`, `g n y ↔ ∀ x < n, R x y` is a
primitive recursive relation. -/
theorem forall_lt (hf : PrimrecRel R) : PrimrecRel fun n y ↦ ∀ x < n, R x y :=
  (hf.forall_mem_list.comp (list_range.comp fst) snd).of_eq (by simp)

end PrimrecRel

namespace Primcodable

variable {α : Type*} [Primcodable α]

open Primrec

instance vector {n} : Primcodable (List.Vector α n) :=
  fast_instance% subtype ((@Primrec.eq ℕ _).comp list_length (const _))

instance finArrow {n} : Primcodable (Fin n → α) :=
  ofEquiv _ (Equiv.vectorEquivFin _ _).symm

end Primcodable

namespace Primrec

variable {α : Type*} {β : Type*} {σ : Type*}
variable [Primcodable α] [Primcodable β] [Primcodable σ]

theorem vector_toList {n} : Primrec (@List.Vector.toList α n) :=
  subtype_val (hp := (@Primrec.eq ℕ _).comp list_length (const _))

theorem vector_toList_iff {n} {f : α → List.Vector β n} :
    (Primrec fun a => (f a).toList) ↔ Primrec f :=
  subtype_val_iff (hp := (@Primrec.eq ℕ _).comp list_length (const _))

theorem vector_cons {n} : Primrec₂ (@List.Vector.cons α n) :=
  vector_toList_iff.1 <| by simpa using list_cons.comp fst (vector_toList_iff.2 snd)

theorem vector_length {n} : Primrec (@List.Vector.length α n) :=
  const _

theorem vector_head {n} : Primrec (@List.Vector.head α n) :=
  option_some_iff.1 <| (list_head?.comp vector_toList).of_eq fun ⟨_ :: _, _⟩ => rfl

theorem vector_tail {n} : Primrec (@List.Vector.tail α n) :=
  vector_toList_iff.1 <| (list_tail.comp vector_toList).of_eq fun ⟨l, h⟩ => by cases l <;> rfl

theorem vector_get {n} : Primrec₂ (@List.Vector.get α n) :=
  option_some_iff.1 <|
    (list_getElem?.comp (vector_toList.comp fst) (fin_val.comp snd)).of_eq fun a => by
      simp [Vector.get_eq_get_toList]

theorem list_ofFn :
    ∀ {n} {f : Fin n → α → σ}, (∀ i, Primrec (f i)) → Primrec fun a => List.ofFn fun i => f i a
  | 0, _, _ => by simp only [List.ofFn_zero]; exact const []
  | n + 1, f, hf => by
    simpa using list_cons.comp (hf 0) (list_ofFn fun i => hf i.succ)

theorem vector_ofFn {n} {f : Fin n → α → σ} (hf : ∀ i, Primrec (f i)) :
    Primrec fun a => List.Vector.ofFn fun i => f i a :=
  vector_toList_iff.1 <| by simp [list_ofFn hf]

theorem vector_get' {n} : Primrec (@List.Vector.get α n) :=
  of_equiv_symm

theorem vector_ofFn' {n} : Primrec (@List.Vector.ofFn α n) :=
  of_equiv

theorem fin_app {n} : Primrec₂ (@id (Fin n → σ)) :=
  (vector_get.comp (vector_ofFn'.comp fst) snd).of_eq fun ⟨v, i⟩ => by simp

theorem fin_curry₁ {n} {f : Fin n → α → σ} : Primrec₂ f ↔ ∀ i, Primrec (f i) :=
  ⟨fun h i => h.comp (const i) .id, fun h =>
    (vector_get.comp ((vector_ofFn h).comp snd) fst).of_eq fun a => by simp⟩

theorem fin_curry {n} {f : α → Fin n → σ} : Primrec f ↔ Primrec₂ f :=
  ⟨fun h => fin_app.comp (h.comp fst) snd, fun h =>
    (vector_get'.comp
          (vector_ofFn fun i => show Primrec fun a => f a i from h.comp .id (const i))).of_eq
      fun a => by funext i; simp⟩

end Primrec

namespace Nat

open List.Vector

/-- An alternative inductive definition of `Primrec` which
  does not use the pairing function on ℕ, and so has to
  work with n-ary functions on ℕ instead of unary functions.
  We prove that this is equivalent to the regular notion
  in `to_prim` and `of_prim`. -/
inductive Primrec' : ∀ {n}, (List.Vector ℕ n → ℕ) → Prop
  | zero : @Primrec' 0 fun _ => 0
  | succ : @Primrec' 1 fun v => succ v.head
  | get {n} (i : Fin n) : Primrec' fun v => v.get i
  | comp {m n f} (g : Fin n → List.Vector ℕ m → ℕ) :
      Primrec' f → (∀ i, Primrec' (g i)) → Primrec' fun a => f (List.Vector.ofFn fun i => g i a)
  | prec {n f g} :
      @Primrec' n f →
        @Primrec' (n + 2) g →
          Primrec' fun v : List.Vector ℕ (n + 1) =>
            v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail)

end Nat

namespace Nat.Primrec'

open List.Vector

theorem to_prim {n f} (pf : @Nat.Primrec' n f) : Primrec f := by
  induction pf with
  | zero => exact .const 0
  | succ => exact _root_.Primrec.succ.comp .vector_head
  | get i => exact Primrec.vector_get.comp .id (.const i)
  | comp _ _ _ hf hg => exact hf.comp (.vector_ofFn fun i => hg i)
  | @prec n f g _ _ hf hg =>
    exact
      .nat_rec' .vector_head (hf.comp Primrec.vector_tail)
        (hg.comp <|
          Primrec.vector_cons.comp (Primrec.fst.comp .snd) <|
          Primrec.vector_cons.comp (Primrec.snd.comp .snd) <|
            (@Primrec.vector_tail _ _ (n + 1)).comp .fst).to₂

theorem of_eq {n} {f g : List.Vector ℕ n → ℕ} (hf : Primrec' f) (H : ∀ i, f i = g i) :
    Primrec' g :=
  (funext H : f = g) ▸ hf

theorem const {n} : ∀ m, @Primrec' n fun _ => m
  | 0 => zero.comp Fin.elim0 fun i => i.elim0
  | m + 1 => succ.comp _ fun _ => const m

theorem head {n : ℕ} : @Primrec' n.succ head :=
  (get 0).of_eq fun v => by simp [get_zero]

theorem tail {n f} (hf : @Primrec' n f) : @Primrec' n.succ fun v => f v.tail :=
  (hf.comp _ fun i => @get _ i.succ).of_eq fun v => by
    rw [← ofFn_get v.tail]; congr; funext i; simp

/-- A function from vectors to vectors is primitive recursive when all of its projections are. -/
def Vec {n m} (f : List.Vector ℕ n → List.Vector ℕ m) : Prop :=
  ∀ i, Primrec' fun v => (f v).get i

protected theorem nil {n} : @Vec n 0 fun _ => nil := fun i => i.elim0

protected theorem cons {n m f g} (hf : @Primrec' n f) (hg : @Vec n m g) :
    Vec fun v => f v ::ᵥ g v := fun i => Fin.cases (by simp [*]) (fun i => by simp [hg i]) i

theorem idv {n} : @Vec n n id :=
  get

theorem comp' {n m f g} (hf : @Primrec' m f) (hg : @Vec n m g) : Primrec' fun v => f (g v) :=
  (hf.comp _ hg).of_eq fun v => by simp

theorem comp₁ (f : ℕ → ℕ) (hf : @Primrec' 1 fun v => f v.head) {n g} (hg : @Primrec' n g) :
    Primrec' fun v => f (g v) :=
  hf.comp _ fun _ => hg

theorem comp₂ (f : ℕ → ℕ → ℕ) (hf : @Primrec' 2 fun v => f v.head v.tail.head) {n g h}
    (hg : @Primrec' n g) (hh : @Primrec' n h) : Primrec' fun v => f (g v) (h v) := by
  simpa using hf.comp' (hg.cons <| hh.cons Primrec'.nil)

theorem prec' {n f g h} (hf : @Primrec' n f) (hg : @Primrec' n g) (hh : @Primrec' (n + 2) h) :
    @Primrec' n fun v => (f v).rec (g v) fun y IH : ℕ => h (y ::ᵥ IH ::ᵥ v) := by
  simpa using comp' (prec hg hh) (hf.cons idv)

theorem pred : @Primrec' 1 fun v => v.head.pred :=
  (prec' head (const 0) head).of_eq fun v => by simp; cases v.head <;> rfl

theorem add : @Primrec' 2 fun v => v.head + v.tail.head :=
  (prec head (succ.comp₁ _ (tail head))).of_eq fun v => by
    simp; induction v.head <;> simp [*, Nat.succ_add]

theorem sub : @Primrec' 2 fun v => v.head - v.tail.head := by
  have : @Primrec' 2 fun v ↦ (fun a b ↦ b - a) v.head v.tail.head := by
    refine (prec head (pred.comp₁ _ (tail head))).of_eq fun v => ?_
    simp; induction v.head <;> simp [*, Nat.sub_add_eq]
  simpa using comp₂ (fun a b => b - a) this (tail head) head

theorem mul : @Primrec' 2 fun v => v.head * v.tail.head :=
  (prec (const 0) (tail (add.comp₂ _ (tail head) head))).of_eq fun v => by
    simp only [succ_eq_add_one, reduceAdd, tail_cons, head_cons]
    induction v.head with
    | zero => simp
    | succ => simp only [succ_mul, *]; rw [add_comm]

theorem if_lt {n a b f g} (ha : @Primrec' n a) (hb : @Primrec' n b) (hf : @Primrec' n f)
    (hg : @Primrec' n g) : @Primrec' n fun v => if a v < b v then f v else g v :=
  (prec' (sub.comp₂ _ hb ha) hg (tail <| tail hf)).of_eq fun v => by
    cases e : b v - a v
    · simp [not_lt.2 (Nat.sub_eq_zero_iff_le.mp e)]
    · simp [Nat.lt_of_sub_eq_succ e]

theorem natPair : @Primrec' 2 fun v => v.head.pair v.tail.head :=
  if_lt head (tail head) (add.comp₂ _ (tail <| mul.comp₂ _ head head) head)
    (add.comp₂ _ (add.comp₂ _ (mul.comp₂ _ head head) head) (tail head))

protected theorem encode : ∀ {n}, @Primrec' n encode
  | 0 => (const 0).of_eq fun v => by rw [v.eq_nil]; rfl
  | _ + 1 =>
    (succ.comp₁ _ (natPair.comp₂ _ head (tail Primrec'.encode))).of_eq fun ⟨_ :: _, _⟩ => rfl

theorem sqrt : @Primrec' 1 fun v => v.head.sqrt := by
  suffices H : ∀ n : ℕ, n.sqrt =
      n.rec 0 fun x y => if x.succ < y.succ * y.succ then y else y.succ by
    simp only [H, succ_eq_add_one]
    have :=
      @prec' 1 _ _
        (fun v => by
          have x := v.head; have y := v.tail.head
          exact if x.succ < y.succ * y.succ then y else y.succ)
        head (const 0) ?_
    · exact this
    have x1 : @Primrec' 3 fun v => v.head.succ := succ.comp₁ _ head
    have y1 : @Primrec' 3 fun v => v.tail.head.succ := succ.comp₁ _ (tail head)
    exact if_lt x1 (mul.comp₂ _ y1 y1) (tail head) y1
  introv; symm
  induction n with
  | zero => simp
  | succ n IH =>
    dsimp; rw [IH]; split_ifs with h
    · exact le_antisymm (Nat.sqrt_le_sqrt (Nat.le_succ _)) (Nat.lt_succ_iff.1 <| Nat.sqrt_lt.2 h)
    · exact Nat.eq_sqrt.2
        ⟨not_lt.1 h, Nat.sqrt_lt.1 <| Nat.lt_succ_iff.2 <| Nat.sqrt_succ_le_succ_sqrt _⟩

theorem unpair₁ {n f} (hf : @Primrec' n f) : @Primrec' n fun v => (f v).unpair.1 := by
  have s := sqrt.comp₁ _ hf
  have fss := sub.comp₂ _ hf (mul.comp₂ _ s s)
  refine (if_lt fss s fss s).of_eq fun v => ?_
  simp [Nat.unpair]; split_ifs <;> rfl

theorem unpair₂ {n f} (hf : @Primrec' n f) : @Primrec' n fun v => (f v).unpair.2 := by
  have s := sqrt.comp₁ _ hf
  have fss := sub.comp₂ _ hf (mul.comp₂ _ s s)
  refine (if_lt fss s s (sub.comp₂ _ fss s)).of_eq fun v => ?_
  simp [Nat.unpair]; split_ifs <;> rfl

theorem of_prim {n f} : Primrec f → @Primrec' n f :=
  suffices ∀ f, Nat.Primrec f → @Primrec' 1 fun v => f v.head from fun hf =>
    (pred.comp₁ _ <|
          (this _ hf).comp₁ (fun m => Encodable.encode <| (@decode (List.Vector ℕ n) _ m).map f)
            Primrec'.encode).of_eq
      fun i => by simp [encodek]
  fun f hf => by
  induction hf with
  | zero => exact const 0
  | succ => exact succ
  | left => exact unpair₁ head
  | right => exact unpair₂ head
  | pair _ _ hf hg => exact natPair.comp₂ _ hf hg
  | comp _ _ hf hg => exact hf.comp₁ _ hg
  | prec _ _ hf hg =>
    simpa using
      prec' (unpair₂ head) (hf.comp₁ _ (unpair₁ head))
        (hg.comp₁ _ <|
          natPair.comp₂ _ (unpair₁ <| tail <| tail head) (natPair.comp₂ _ head (tail head)))

theorem prim_iff {n f} : @Primrec' n f ↔ Primrec f :=
  ⟨to_prim, of_prim⟩

theorem prim_iff₁ {f : ℕ → ℕ} : (@Primrec' 1 fun v => f v.head) ↔ Primrec f :=
  prim_iff.trans
    ⟨fun h => (h.comp <| .vector_ofFn fun _ => .id).of_eq fun v => by simp, fun h =>
      h.comp .vector_head⟩

theorem prim_iff₂ {f : ℕ → ℕ → ℕ} : (@Primrec' 2 fun v => f v.head v.tail.head) ↔ Primrec₂ f :=
  prim_iff.trans
    ⟨fun h => (h.comp <| Primrec.vector_cons.comp .fst <|
      Primrec.vector_cons.comp .snd (.const nil)).of_eq fun v => by simp,
    fun h => h.comp .vector_head (Primrec.vector_head.comp .vector_tail)⟩

theorem vec_iff {m n f} : @Vec m n f ↔ Primrec f :=
  ⟨fun h => by simpa using Primrec.vector_ofFn fun i => to_prim (h i), fun h i =>
    of_prim <| Primrec.vector_get.comp h (.const i)⟩

end Nat.Primrec'

theorem Primrec.nat_sqrt : Primrec Nat.sqrt :=
  Nat.Primrec'.prim_iff₁.1 Nat.Primrec'.sqrt

end
section
/-
Copyright (c) 2017 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Jeremy Avigad, Simon Hudon
-/


/-!
# Partial functions

This file defines partial functions. Partial functions are like functions, except they can also be
"undefined" on some inputs. We define them as functions `α → Part β`.

## Definitions

* `PFun α β`: Type of partial functions from `α` to `β`. Defined as `α → Part β` and denoted
  `α →. β`.
* `PFun.Dom`: Domain of a partial function. Set of values on which it is defined. Not to be confused
  with the domain of a function `α → β`, which is a type (`α` presently).
* `PFun.fn`: Evaluation of a partial function. Takes in an element and a proof it belongs to the
  partial function's `Dom`.
* `PFun.asSubtype`: Returns a partial function as a function from its `Dom`.
* `PFun.toSubtype`: Restricts the codomain of a function to a subtype.
* `PFun.evalOpt`: Returns a partial function with a decidable `Dom` as a function `a → Option β`.
* `PFun.lift`: Turns a function into a partial function.
* `PFun.id`: The identity as a partial function.
* `PFun.comp`: Composition of partial functions.
* `PFun.restrict`: Restriction of a partial function to a smaller `Dom`.
* `PFun.res`: Turns a function into a partial function with a prescribed domain.
* `PFun.fix` : First return map of a partial function `f : α →. β ⊕ α`.
* `PFun.fixInduction`: A recursion principle for `PFun.fix`.

### Partial functions as relations

Partial functions can be considered as relations, so we specialize some `Rel` definitions to `PFun`:
* `PFun.image`: Image of a set under a partial function.
* `PFun.ran`: Range of a partial function.
* `PFun.preimage`: Preimage of a set under a partial function.
* `PFun.core`: Core of a set under a partial function.
* `PFun.graph`: Graph of a partial function `a →. β` as a `Set (α × β)`.
* `PFun.graph'`: Graph of a partial function `a →. β` as a `Rel α β`.

### `PFun α` as a monad

Monad operations:
* `PFun.pure`: The monad `pure` function, the constant `x` function.
* `PFun.bind`: The monad `bind` function, pointwise `Part.bind`
* `PFun.map`: The monad `map` function, pointwise `Part.map`.
-/


open Function

/-- `PFun α β`, or `α →. β`, is the type of partial functions from
  `α` to `β`. It is defined as `α → Part β`. -/
def PFun (α β : Type*) :=
  α → Part β

/-- `α →. β` is notation for the type `PFun α β` of partial functions from `α` to `β`. -/
infixr:25 " →. " => PFun

namespace PFun

variable {α β γ δ ε ι : Type*}

instance inhabited : Inhabited (α →. β) :=
  ⟨fun _ => Part.none⟩

/-- The domain of a partial function -/
def Dom (f : α →. β) : Set α :=
  {a | (f a).Dom}

@[simp]
theorem mem_dom (f : α →. β) (x : α) : x ∈ Dom f ↔ ∃ y, y ∈ f x := by simp [Dom, Part.dom_iff_mem]

@[simp]
theorem dom_mk (p : α → Prop) (f : ∀ a, p a → β) : (PFun.Dom fun x => ⟨p x, f x⟩) = { x | p x } :=
  rfl

theorem dom_eq (f : α →. β) : Dom f = { x | ∃ y, y ∈ f x } :=
  Set.ext (mem_dom f)

/-- Evaluate a partial function -/
def fn (f : α →. β) (a : α) : a ∈ Dom f → β :=
  (f a).get

@[simp]
theorem fn_apply (f : α →. β) (a : α) : f.fn a = (f a).get :=
  rfl

/-- Evaluate a partial function to return an `Option` -/
def evalOpt (f : α →. β) [D : DecidablePred (· ∈ Dom f)] (x : α) : Option β :=
  @Part.toOption _ _ (D x)

/-- Partial function extensionality -/
theorem ext' {f g : α →. β} (H1 : ∀ a, a ∈ Dom f ↔ a ∈ Dom g) (H2 : ∀ a p q, f.fn a p = g.fn a q) :
    f = g :=
  funext fun a => Part.ext' (H1 a) (H2 a)

@[ext]
theorem ext {f g : α →. β} (H : ∀ a b, b ∈ f a ↔ b ∈ g a) : f = g :=
  funext fun a => Part.ext (H a)

/-- Turns a partial function into a function out of its domain. -/
def asSubtype (f : α →. β) (s : f.Dom) : β :=
  f.fn s s.2

/-- The type of partial functions `α →. β` is equivalent to
the type of pairs `(p : α → Prop, f : Subtype p → β)`. -/
def equivSubtype : (α →. β) ≃ Σ p : α → Prop, Subtype p → β :=
  ⟨fun f => ⟨fun a => (f a).Dom, asSubtype f⟩, fun f x => ⟨f.1 x, fun h => f.2 ⟨x, h⟩⟩, fun _ =>
    funext fun _ => Part.eta _, fun ⟨p, f⟩ => by dsimp; congr⟩

theorem asSubtype_eq_of_mem {f : α →. β} {x : α} {y : β} (fxy : y ∈ f x) (domx : x ∈ f.Dom) :
    f.asSubtype ⟨x, domx⟩ = y :=
  Part.mem_unique (Part.get_mem _) fxy

/-- Turn a total function into a partial function. -/
@[coe]
protected def lift (f : α → β) : α →. β := fun a => Part.some (f a)

instance coe : Coe (α → β) (α →. β) :=
  ⟨PFun.lift⟩

@[simp]
theorem coe_val (f : α → β) (a : α) : (f : α →. β) a = Part.some (f a) :=
  rfl

@[simp, grind =]
theorem dom_coe (f : α → β) : (f : α →. β).Dom = Set.univ :=
  rfl

theorem lift_injective : Injective (PFun.lift : (α → β) → α →. β) := fun _ _ h =>
  funext fun a => Part.some_injective <| congr_fun h a

/-- Graph of a partial function `f` as the set of pairs `(x, f x)` where `x` is in the domain of
`f`. -/
def graph (f : α →. β) : Set (α × β) :=
  { p | p.2 ∈ f p.1 }

/-- Graph of a partial function as a relation. `x` and `y` are related iff `f x` is defined and
"equals" `y`. -/
def graph' (f : α →. β) : SetRel α β := {(x, y) : α × β | y ∈ f x}

/-- The range of a partial function is the set of values
  `f x` where `x` is in the domain of `f`. -/
def ran (f : α →. β) : Set β :=
  { b | ∃ a, b ∈ f a }

@[simp, grind =]
lemma ran_coe (f : α → β) : (↑f : α →. β).ran = Set.range f := by
  ext x
  simp [ran, eq_comm]

@[simp]
lemma ran_eq_empty_iff_dom_eq_empty (f : α →. β) : f.ran = ∅ ↔ f.Dom = ∅ := by
  simp only [ran, Set.ext_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, mem_dom]
  grind

/-- Restrict a partial function to a smaller domain. -/
def restrict (f : α →. β) {p : Set α} (H : p ⊆ f.Dom) : α →. β := fun x =>
  (f x).restrict (x ∈ p) (@H x)

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem mem_restrict {f : α →. β} {s : Set α} (h : s ⊆ f.Dom) (a : α) (b : β) :
    b ∈ f.restrict h a ↔ a ∈ s ∧ b ∈ f a := by simp [restrict]

@[simp]
lemma dom_restrict {f : α →. β} {S : Set α} (hS : S ⊆ f.Dom) : (f.restrict hS).Dom = S := by
  ext a
  simp only [mem_dom, mem_restrict, exists_and_left, and_iff_left_iff_imp]
  exact fun haS ↦ Part.dom_iff_mem.mp (hS haS)

@[simp]
lemma restrict_restrict {f : α →. β} {S T : Set α} (hS : S ⊆ f.Dom) (hT : T ⊆ (f.restrict hS).Dom) :
    (f.restrict hS).restrict hT = f.restrict (p := S ∩ T) (by grind) := by
  ext a x
  grind [mem_restrict]

/-- Turns a function into a partial function with a prescribed domain. -/
def res (f : α → β) (s : Set α) : α →. β :=
  (PFun.lift f).restrict s.subset_univ

set_option backward.isDefEq.respectTransparency false in
theorem mem_res (f : α → β) (s : Set α) (a : α) (b : β) : b ∈ res f s a ↔ a ∈ s ∧ f a = b := by
  simp [res, @eq_comm _ b]

theorem res_univ (f : α → β) : PFun.res f Set.univ = f :=
  rfl

theorem dom_iff_graph (f : α →. β) (x : α) : x ∈ f.Dom ↔ ∃ y, (x, y) ∈ f.graph :=
  Part.dom_iff_mem

theorem lift_graph {f : α → β} {a b} : (a, b) ∈ (f : α →. β).graph ↔ f a = b :=
  show (∃ _ : True, f a = b) ↔ f a = b by simp

/-- The monad `pure` function, the total constant `x` function -/
protected def pure (x : β) : α →. β := fun _ => Part.some x

/-- The monad `bind` function, pointwise `Part.bind` -/
def bind (f : α →. β) (g : β → α →. γ) : α →. γ := fun a => (f a).bind fun b => g b a

@[simp]
theorem bind_apply (f : α →. β) (g : β → α →. γ) (a : α) : f.bind g a = (f a).bind fun b => g b a :=
  rfl

/-- The monad `map` function, pointwise `Part.map` -/
def map (f : β → γ) (g : α →. β) : α →. γ := fun a => (g a).map f

@[simp]
lemma dom_map (g : β → γ) (f : α →. β) : (f.map g).Dom = f.Dom := by
  ext a
  simp only [mem_dom, PFun.map, Part.mem_map_iff]
  grind

@[simp]
lemma mem_map (g : β → γ) (f : α →. β) (a : α) (c : γ) :
    c ∈ (f.map g) a ↔ ∃ b ∈ f a, g b = c := by
  simp [PFun.map]

@[simp]
lemma ran_map (g : β → γ) (f : α →. β) : (f.map g).ran = g '' f.ran := by
  ext c
  simp only [ran, mem_map]
  grind

instance monad : Monad (PFun α) where
  pure := PFun.pure
  bind := PFun.bind
  map := PFun.map

instance lawfulMonad : LawfulMonad (PFun α) := LawfulMonad.mk'
  (bind_pure_comp := fun _ _ => funext fun _ => Part.bind_some_eq_map _ _)
  (id_map := fun f => by funext a; dsimp [Functor.map, PFun.map]; cases f a; rfl)
  (pure_bind := fun x f => funext fun _ => Part.bind_some _ (f x))
  (bind_assoc := fun f g k => funext fun a => (f a).bind_assoc (fun b => g b a) fun b => k b a)

theorem pure_defined (p : Set α) (x : β) : p ⊆ (@PFun.pure α _ x).Dom :=
  p.subset_univ

theorem bind_defined {α β γ} (p : Set α) {f : α →. β} {g : β → α →. γ} (H1 : p ⊆ f.Dom)
    (H2 : ∀ x, p ⊆ (g x).Dom) : p ⊆ (f >>= g).Dom := fun a ha =>
  (⟨H1 ha, H2 _ ha⟩ : a ∈ (f >>= g).Dom)

/-- First return map. Transforms a partial function `f : α →. β ⊕ α` into the partial function
`α →. β` which sends `a : α` to the first value in `β` it hits by iterating `f`, if such a value
exists. By abusing notation to illustrate, either `f a` is in the `β` part of `β ⊕ α` (in which
case `f.fix a` returns `f a`), or it is undefined (in which case `f.fix a` is undefined as well), or
it is in the `α` part of `β ⊕ α` (in which case we repeat the procedure, so `f.fix a` will return
`f.fix (f a)`). -/
def fix (f : α →. β ⊕ α) : α →. β := fun a =>
  Part.assert (Acc (fun x y => Sum.inr x ∈ f y) a) fun h =>
    WellFounded.fixF
      (fun a IH =>
        Part.assert (f a).Dom fun hf =>
          match e : (f a).get hf with
          | Sum.inl b => Part.some b
          | Sum.inr a' => IH a' ⟨hf, e⟩)
      a h

theorem dom_of_mem_fix {f : α →. β ⊕ α} {a : α} {b : β} (h : b ∈ f.fix a) : (f a).Dom := by
  let ⟨h₁, h₂⟩ := Part.mem_assert_iff.1 h
  rw [WellFounded.fixF_eq] at h₂; exact h₂.fst.fst

theorem mem_fix_iff {f : α →. β ⊕ α} {a : α} {b : β} :
    b ∈ f.fix a ↔ Sum.inl b ∈ f a ∨ ∃ a', Sum.inr a' ∈ f a ∧ b ∈ f.fix a' :=
  ⟨fun h => by
    let ⟨h₁, h₂⟩ := Part.mem_assert_iff.1 h
    rw [WellFounded.fixF_eq] at h₂
    simp only [Part.mem_assert_iff] at h₂
    obtain ⟨h₂, h₃⟩ := h₂
    split at h₃
    next e => simp only [Part.mem_some_iff] at h₃; subst b; exact Or.inl ⟨h₂, e⟩
    next e => exact Or.inr ⟨_, ⟨_, e⟩, Part.mem_assert _ h₃⟩,
   fun h => by
    simp only [fix, Part.mem_assert_iff]
    rcases h with (⟨h₁, h₂⟩ | ⟨a', h, h₃⟩)
    · refine ⟨⟨_, fun y h' => ?_⟩, ?_⟩
      · injection Part.mem_unique ⟨h₁, h₂⟩ h'
      · rw [WellFounded.fixF_eq]
        -- Porting note: used to be simp [h₁, h₂]
        apply Part.mem_assert h₁
        split
        next e =>
          injection h₂.symm.trans e with h; simp [h]
        next e =>
          injection h₂.symm.trans e
    · simp only [fix, Part.mem_assert_iff] at h₃
      obtain ⟨h₃, h₄⟩ := h₃
      refine ⟨⟨_, fun y h' => ?_⟩, ?_⟩
      · injection Part.mem_unique h h' with e
        exact e ▸ h₃
      · obtain ⟨h₁, h₂⟩ := h
        grind [WellFounded.fixF_eq]⟩

/-- If advancing one step from `a` leads to `b : β`, then `f.fix a = b` -/
theorem fix_stop {f : α →. β ⊕ α} {b : β} {a : α} (hb : Sum.inl b ∈ f a) : b ∈ f.fix a := by
  rw [PFun.mem_fix_iff]
  exact Or.inl hb

/-- If advancing one step from `a` on `f` leads to `a' : α`, then `f.fix a = f.fix a'` -/
theorem fix_fwd_eq {f : α →. β ⊕ α} {a a' : α} (ha' : Sum.inr a' ∈ f a) : f.fix a = f.fix a' := by
  ext b; constructor
  · intro h
    obtain h' | ⟨a, h', e'⟩ := mem_fix_iff.1 h <;> cases Part.mem_unique ha' h'
    exact e'
  · intro h
    rw [PFun.mem_fix_iff]
    exact Or.inr ⟨a', ha', h⟩

theorem fix_fwd {f : α →. β ⊕ α} {b : β} {a a' : α} (hb : b ∈ f.fix a) (ha' : Sum.inr a' ∈ f a) :
    b ∈ f.fix a' := by rwa [← fix_fwd_eq ha']

/-- A recursion principle for `PFun.fix`. -/
@[elab_as_elim]
def fixInduction {C : α → Sort*} {f : α →. β ⊕ α} {b : β} {a : α} (h : b ∈ f.fix a)
    (H : ∀ a', b ∈ f.fix a' → (∀ a'', Sum.inr a'' ∈ f a' → C a'') → C a') : C a := by
  have h₂ := (Part.mem_assert_iff.1 h).snd
  generalize_proofs at h₂
  clear h
  induction ‹Acc (Sum.inr · ∈ f ·) a› with | intro a ha IH => _
  have h : b ∈ f.fix a := Part.mem_assert_iff.2 ⟨⟨a, ha⟩, h₂⟩
  exact H a h fun a' fa' => IH a' fa' (Part.mem_assert_iff.1 (fix_fwd h fa')).snd

theorem fixInduction_spec {C : α → Sort*} {f : α →. β ⊕ α} {b : β} {a : α} (h : b ∈ f.fix a)
    (H : ∀ a', b ∈ f.fix a' → (∀ a'', Sum.inr a'' ∈ f a' → C a'') → C a') :
    @fixInduction _ _ C _ _ _ h H = H a h fun _ h' => fixInduction (fix_fwd h h') H := by
  unfold fixInduction
  generalize_proofs
  induction ‹Acc _ _›
  rfl

/-- Another induction lemma for `b ∈ f.fix a` which allows one to prove a predicate `P` holds for
`a` given that `f a` inherits `P` from `a` and `P` holds for preimages of `b`.
-/
@[elab_as_elim]
def fixInduction' {C : α → Sort*} {f : α →. β ⊕ α} {b : β} {a : α}
    (h : b ∈ f.fix a) (hbase : ∀ a_final : α, Sum.inl b ∈ f a_final → C a_final)
    (hind : ∀ a₀ a₁ : α, b ∈ f.fix a₁ → Sum.inr a₁ ∈ f a₀ → C a₁ → C a₀) : C a := by
  refine fixInduction h fun a' h ih => ?_
  rcases e : (f a').get (dom_of_mem_fix h) with b' | a'' <;> replace e : _ ∈ f a' := ⟨_, e⟩
  · apply hbase
    convert e
    exact Part.mem_unique h (fix_stop e)
  · exact hind _ _ (fix_fwd h e) e (ih _ e)

theorem fixInduction'_stop {C : α → Sort*} {f : α →. β ⊕ α} {b : β} {a : α} (h : b ∈ f.fix a)
    (fa : Sum.inl b ∈ f a) (hbase : ∀ a_final : α, Sum.inl b ∈ f a_final → C a_final)
    (hind : ∀ a₀ a₁ : α, b ∈ f.fix a₁ → Sum.inr a₁ ∈ f a₀ → C a₁ → C a₀) :
    @fixInduction' _ _ C _ _ _ h hbase hind = hbase a fa := by
  unfold fixInduction'
  rw [fixInduction_spec]
  -- Porting note: the explicit motive required because `simp` does not apply `Part.get_eq_of_mem`
  refine Eq.rec (motive := fun x e ↦
      Sum.casesOn x ?_ ?_ (Eq.trans (Part.get_eq_of_mem fa (dom_of_mem_fix h)) e) = hbase a fa) ?_
    (Part.get_eq_of_mem fa (dom_of_mem_fix h)).symm
  simp

theorem fixInduction'_fwd {C : α → Sort*} {f : α →. β ⊕ α} {b : β} {a a' : α} (h : b ∈ f.fix a)
    (h' : b ∈ f.fix a') (fa : Sum.inr a' ∈ f a)
    (hbase : ∀ a_final : α, Sum.inl b ∈ f a_final → C a_final)
    (hind : ∀ a₀ a₁ : α, b ∈ f.fix a₁ → Sum.inr a₁ ∈ f a₀ → C a₁ → C a₀) :
    @fixInduction' _ _ C _ _ _ h hbase hind = hind a a' h' fa (fixInduction' h' hbase hind) := by
  unfold fixInduction'
  rw [fixInduction_spec]
  -- Porting note: the explicit motive required because `simp` does not apply `Part.get_eq_of_mem`
  refine Eq.rec (motive := fun x e =>
      Sum.casesOn (motive := fun y => (f a).get (dom_of_mem_fix h) = y → C a) x ?_ ?_
      (Eq.trans (Part.get_eq_of_mem fa (dom_of_mem_fix h)) e) = _) ?_
    (Part.get_eq_of_mem fa (dom_of_mem_fix h)).symm
  simp

variable (f : α →. β)

/-- Image of a set under a partial function. -/
def image (s : Set α) : Set β :=
  f.graph'.image s

theorem image_def (s : Set α) : f.image s = { y | ∃ x ∈ s, y ∈ f x } :=
  rfl

@[simp]
theorem mem_image (y : β) (s : Set α) : y ∈ f.image s ↔ ∃ x ∈ s, y ∈ f x :=
  Iff.rfl

@[gcongr]
theorem image_mono {s t : Set α} (h : s ⊆ t) : f.image s ⊆ f.image t :=
  SetRel.image_mono h

theorem image_inter (s t : Set α) : f.image (s ∩ t) ⊆ f.image s ∩ f.image t :=
  SetRel.image_inter_subset _

theorem image_union (s t : Set α) : f.image (s ∪ t) = f.image s ∪ f.image t :=
  SetRel.image_union _ s t

lemma image_subset_ran {S : Set α} : f.image S ⊆ f.ran := by
  intro a
  grind [mem_image, ran]

@[simp]
lemma ran_restrict {S : Set α} (hS : S ⊆ f.Dom) : (f.restrict hS).ran = f.image S := by
  ext a
  simp [ran]

@[simp]
lemma image_map (g : β → γ) (f : α →. β) (S : Set α) : (f.map g).image S = g '' f.image S := by
  ext a
  grind [mem_image, mem_map]

/-- Preimage of a set under a partial function. -/
def preimage (s : Set β) : Set α := f.graph'.preimage s

theorem Preimage_def (s : Set β) : f.preimage s = { x | ∃ y ∈ s, y ∈ f x } :=
  rfl

@[simp, grind =]
theorem mem_preimage (s : Set β) (x : α) : x ∈ f.preimage s ↔ ∃ y ∈ s, y ∈ f x :=
  Iff.rfl

@[simp, grind .]
theorem preimage_subset_dom (s : Set β) : f.preimage s ⊆ f.Dom := fun _ ⟨y, _, fxy⟩ =>
  Part.dom_iff_mem.mpr ⟨y, fxy⟩

@[gcongr]
theorem preimage_mono {s t : Set β} (h : s ⊆ t) : f.preimage s ⊆ f.preimage t :=
  SetRel.preimage_mono h

theorem preimage_inter (s t : Set β) : f.preimage (s ∩ t) = f.preimage s ∩ f.preimage t := by
  grind

theorem preimage_union (s t : Set β) : f.preimage (s ∪ t) = f.preimage s ∪ f.preimage t :=
  SetRel.preimage_union _ s t

@[simp]
theorem preimage_univ : f.preimage Set.univ = f.Dom := by ext; simp [mem_preimage, mem_dom]

theorem coe_preimage (f : α → β) (s : Set β) : (f : α →. β).preimage s = f ⁻¹' s := by ext; simp

@[simp]
theorem preimage_empty : f.preimage ∅ = ∅ := by ext; simp [mem_preimage]

theorem disjoint_preimage_of_disjoint {s t : Set β} (h : Disjoint s t) :
    Disjoint (f.preimage s) (f.preimage t) := by
  rw [Set.disjoint_iff_inter_eq_empty] at h ⊢
  rw [← preimage_inter, h]
  simp [preimage]

@[simp]
lemma preimage_restrict {S : Set α} {T : Set β} (hS : S ⊆ f.Dom) :
    (f.restrict hS).preimage T = f.preimage T ∩ S := by
  ext a
  simp only [mem_preimage, mem_restrict]
  grind

@[simp]
lemma preimage_map (g : β → γ) (S : Set γ) : (PFun.map g f).preimage S = f.preimage (g ⁻¹' S) := by
  ext a
  simp only [mem_preimage, mem_map]
  grind

/-- Core of a set `s : Set β` with respect to a partial function `f : α →. β`. Set of all `a : α`
such that `f a ∈ s`, if `f a` is defined. -/
def core (s : Set β) : Set α :=
  f.graph'.core s

theorem core_def (s : Set β) : f.core s = { x | ∀ y, y ∈ f x → y ∈ s } :=
  rfl

@[simp]
theorem mem_core (x : α) (s : Set β) : x ∈ f.core s ↔ ∀ y, y ∈ f x → y ∈ s :=
  Iff.rfl

theorem compl_dom_subset_core (s : Set β) : f.Domᶜ ⊆ f.core s := fun x hx y fxy =>
  absurd ((mem_dom f x).mpr ⟨y, fxy⟩) hx

theorem core_mono {s t : Set β} (h : s ⊆ t) : f.core s ⊆ f.core t :=
  SetRel.core_mono h

theorem core_inter (s t : Set β) : f.core (s ∩ t) = f.core s ∩ f.core t :=
  SetRel.core_inter _ s t

theorem mem_core_res (f : α → β) (s : Set α) (t : Set β) (x : α) :
    x ∈ (res f s).core t ↔ x ∈ s → f x ∈ t := by simp [mem_core, mem_res]

theorem core_res (f : α → β) (s : Set α) (t : Set β) : (res f s).core t = sᶜ ∪ f ⁻¹' t := by
  ext x
  rw [mem_core_res]
  by_cases h : x ∈ s <;> simp [h]

theorem core_restrict (f : α → β) (s : Set β) : (f : α →. β).core s = s.preimage f := by
  ext x; simp [core_def]

theorem preimage_subset_core (f : α →. β) (s : Set β) : f.preimage s ⊆ f.core s :=
  fun _ ⟨y, ys, fxy⟩ y' fxy' =>
  have : y = y' := Part.mem_unique fxy fxy'
  this ▸ ys

theorem preimage_eq (f : α →. β) (s : Set β) : f.preimage s = f.core s ∩ f.Dom :=
  Set.eq_of_subset_of_subset (Set.subset_inter (f.preimage_subset_core s) (f.preimage_subset_dom s))
    fun x ⟨xcore, xdom⟩ =>
    let y := (f x).get xdom
    have ys : y ∈ s := xcore (Part.get_mem _)
    show x ∈ f.preimage s from ⟨(f x).get xdom, ys, Part.get_mem _⟩

theorem core_eq (f : α →. β) (s : Set β) : f.core s = f.preimage s ∪ f.Domᶜ := by
  rw [preimage_eq, Set.inter_union_distrib_right, Set.union_comm (Dom f), Set.compl_union_self,
    Set.inter_univ, Set.union_eq_self_of_subset_right (f.compl_dom_subset_core s)]

theorem preimage_asSubtype (f : α →. β) (s : Set β) :
    f.asSubtype ⁻¹' s = Subtype.val ⁻¹' f.preimage s := by
  ext x
  simp only [Set.mem_preimage, PFun.asSubtype, PFun.mem_preimage]
  show f.fn x.val _ ∈ s ↔ ∃ y ∈ s, y ∈ f x.val
  exact
    Iff.intro (fun h => ⟨_, h, Part.get_mem _⟩) fun ⟨y, ys, fxy⟩ =>
      have : f.fn x.val x.property ∈ f x.val := Part.get_mem _
      Part.mem_unique fxy this ▸ ys

/-- Turns a function into a partial function to a subtype. -/
def toSubtype (p : β → Prop) (f : α → β) : α →. Subtype p := fun a => ⟨p (f a), Subtype.mk _⟩

@[simp]
theorem dom_toSubtype (p : β → Prop) (f : α → β) : (toSubtype p f).Dom = { a | p (f a) } :=
  rfl

@[simp]
theorem toSubtype_apply (p : β → Prop) (f : α → β) (a : α) :
    toSubtype p f a = ⟨p (f a), Subtype.mk _⟩ :=
  rfl

theorem dom_toSubtype_apply_iff {p : β → Prop} {f : α → β} {a : α} :
    (toSubtype p f a).Dom ↔ p (f a) :=
  Iff.rfl

theorem mem_toSubtype_iff {p : β → Prop} {f : α → β} {a : α} {b : Subtype p} :
    b ∈ toSubtype p f a ↔ ↑b = f a := by
  rw [toSubtype_apply, Part.mem_mk_iff, exists_subtype_mk_eq_iff, eq_comm]

/-- The identity as a partial function -/
protected def id (α : Type*) : α →. α :=
  Part.some

@[simp, norm_cast]
theorem coe_id (α : Type*) : ((id : α → α) : α →. α) = PFun.id α :=
  rfl

@[simp]
theorem id_apply (a : α) : PFun.id α a = Part.some a :=
  rfl

/-- Composition of partial functions as a partial function. -/
def comp (f : β →. γ) (g : α →. β) : α →. γ := fun a => (g a).bind f

@[simp, grind =]
theorem comp_apply (f : β →. γ) (g : α →. β) (a : α) : f.comp g a = (g a).bind f :=
  rfl

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem id_comp (f : α →. β) : (PFun.id β).comp f = f :=
  ext fun _ _ => by simp

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem comp_id (f : α →. β) : f.comp (PFun.id α) = f :=
  ext fun _ _ => by simp

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem dom_comp (f : β →. γ) (g : α →. β) : (f.comp g).Dom = g.preimage f.Dom := by
  ext
  simp
  grind

@[simp]
theorem preimage_comp (f : β →. γ) (g : α →. β) (s : Set γ) :
    (f.comp g).preimage s = g.preimage (f.preimage s) := by
  grind

@[simp]
theorem Part.bind_comp (f : β →. γ) (g : α →. β) (a : Part α) :
    a.bind (f.comp g) = (a.bind g).bind f := by
  ext
  grind

@[simp]
theorem comp_assoc (f : γ →. δ) (g : β →. γ) (h : α →. β) : (f.comp g).comp h = f.comp (g.comp h) :=
  ext fun _ _ => by simp only [comp_apply, Part.bind_comp]

set_option backward.isDefEq.respectTransparency false in
-- This can't be `simp`
theorem coe_comp (g : β → γ) (f : α → β) : ((g ∘ f : α → γ) : α →. γ) = (g : β →. γ).comp f :=
  ext fun _ _ => by simp only [coe_val, comp_apply, Function.comp, Part.bind_some]

/-- Product of partial functions. -/
def prodLift (f : α →. β) (g : α →. γ) : α →. β × γ := fun x =>
  ⟨(f x).Dom ∧ (g x).Dom, fun h => ((f x).get h.1, (g x).get h.2)⟩

@[simp]
theorem dom_prodLift (f : α →. β) (g : α →. γ) :
    (f.prodLift g).Dom = { x | (f x).Dom ∧ (g x).Dom } :=
  rfl

theorem get_prodLift (f : α →. β) (g : α →. γ) (x : α) (h) :
    (f.prodLift g x).get h = ((f x).get h.1, (g x).get h.2) :=
  rfl

@[simp]
theorem prodLift_apply (f : α →. β) (g : α →. γ) (x : α) :
    f.prodLift g x = ⟨(f x).Dom ∧ (g x).Dom, fun h => ((f x).get h.1, (g x).get h.2)⟩ :=
  rfl

theorem mem_prodLift {f : α →. β} {g : α →. γ} {x : α} {y : β × γ} :
    y ∈ f.prodLift g x ↔ y.1 ∈ f x ∧ y.2 ∈ g x := by
  trans ∃ hp hq, (f x).get hp = y.1 ∧ (g x).get hq = y.2
  · simp only [prodLift, Part.mem_mk_iff, And.exists, Prod.ext_iff]
  · simp only [exists_and_left, exists_and_right, Membership.mem, Part.Mem]

/-- Product of partial functions. -/
def prodMap (f : α →. γ) (g : β →. δ) : α × β →. γ × δ := fun x =>
  ⟨(f x.1).Dom ∧ (g x.2).Dom, fun h => ((f x.1).get h.1, (g x.2).get h.2)⟩

@[simp]
theorem dom_prodMap (f : α →. γ) (g : β →. δ) :
    (f.prodMap g).Dom = { x | (f x.1).Dom ∧ (g x.2).Dom } :=
  rfl

theorem get_prodMap (f : α →. γ) (g : β →. δ) (x : α × β) (h) :
    (f.prodMap g x).get h = ((f x.1).get h.1, (g x.2).get h.2) :=
  rfl

@[simp]
theorem prodMap_apply (f : α →. γ) (g : β →. δ) (x : α × β) :
    f.prodMap g x = ⟨(f x.1).Dom ∧ (g x.2).Dom, fun h => ((f x.1).get h.1, (g x.2).get h.2)⟩ :=
  rfl

theorem mem_prodMap {f : α →. γ} {g : β →. δ} {x : α × β} {y : γ × δ} :
    y ∈ f.prodMap g x ↔ y.1 ∈ f x.1 ∧ y.2 ∈ g x.2 := by
  trans ∃ hp hq, (f x.1).get hp = y.1 ∧ (g x.2).get hq = y.2
  · simp only [prodMap, Part.mem_mk_iff, And.exists, Prod.ext_iff]
  · simp only [exists_and_left, exists_and_right, Membership.mem, Part.Mem]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem prodLift_fst_comp_snd_comp (f : α →. γ) (g : β →. δ) :
    prodLift (f.comp ((Prod.fst : α × β → α) : α × β →. α))
        (g.comp ((Prod.snd : α × β → β) : α × β →. β)) =
      prodMap f g := by
  aesop

@[simp]
theorem prodMap_id_id : (PFun.id α).prodMap (PFun.id β) = PFun.id _ := by
  aesop

@[simp]
theorem prodMap_comp_comp (f₁ : α →. β) (f₂ : β →. γ) (g₁ : δ →. ε) (g₂ : ε →. ι) :
    (f₂.comp f₁).prodMap (g₂.comp g₁) = (f₂.prodMap g₂).comp (f₁.prodMap g₁) :=
  -- `aesop` can prove this but takes over a second, so we do it manually
  ext <| fun ⟨_, _⟩ ⟨_, _⟩ ↦
  ⟨fun ⟨⟨⟨h1l1, h1l2⟩, ⟨h1r1, h1r2⟩⟩, h2⟩ ↦ ⟨⟨⟨h1l1, h1r1⟩, ⟨h1l2, h1r2⟩⟩, h2⟩,
   fun ⟨⟨⟨h1l1, h1r1⟩, ⟨h1l2, h1r2⟩⟩, h2⟩ ↦ ⟨⟨⟨h1l1, h1l2⟩, ⟨h1r1, h1r2⟩⟩, h2⟩⟩

end PFun

end
section
/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/


/-!
# The partial recursive functions

The partial recursive functions are defined similarly to the primitive
recursive functions, but now all functions are partial, implemented
using the `Part` monad, and there is an additional operation, called
μ-recursion, which performs unbounded minimization: `μ f` returns the
least natural number `n` for which `f n = 0`, or diverges if such `n` doesn't exist.

## Main definitions

- `Nat.Partrec f`: `f` is partial recursive, for functions `f : ℕ →. ℕ`
- `Partrec f`: `f` is partial recursive, for partial functions between `Primcodable` types
- `Computable f`: `f` is partial recursive, for total functions between `Primcodable` types

## References

* [Mario Carneiro, *Formalizing computability theory via partial recursive functions*][carneiro2019]
-/


open List (Vector)
open Encodable Denumerable Part

attribute [-simp] not_forall

namespace Nat

section Rfind

variable (p : ℕ →. Bool)

private def lbp (m n : ℕ) : Prop :=
  m = n + 1 ∧ ∀ k ≤ n, false ∈ p k

private theorem wf_lbp (H : ∃ n, true ∈ p n ∧ ∀ k < n, (p k).Dom) : WellFounded (lbp p) :=
  ⟨by
    let ⟨n, pn⟩ := H
    suffices ∀ m k, n ≤ k + m → Acc (lbp p) k by exact fun a => this _ _ (Nat.le_add_left _ _)
    intro m k kn
    induction m generalizing k with (refine ⟨_, fun y r => ?_⟩; rcases r with ⟨rfl, a⟩)
    | zero => injection mem_unique pn.1 (a _ kn)
    | succ m IH => exact IH _ (by rw [Nat.add_right_comm]; exact kn)⟩

variable (H : ∃ n, true ∈ p n ∧ ∀ k < n, (p k).Dom)

/-- Find the smallest `n` satisfying `p n`, where all `p k` for `k < n` are defined as false.
Returns a subtype. -/
def rfindX : { n // true ∈ p n ∧ ∀ m < n, false ∈ p m } :=
  suffices ∀ k, (∀ n < k, false ∈ p n) → { n // true ∈ p n ∧ ∀ m < n, false ∈ p m } from
    this 0 fun _ => (Nat.not_lt_zero _).elim
  @WellFounded.fix _ _ (lbp p) (wf_lbp p H)
    (by
      intro m IH al
      have pm : (p m).Dom := by
        rcases H with ⟨n, h₁, h₂⟩
        rcases lt_trichotomy m n with (h₃ | h₃ | h₃)
        · exact h₂ _ h₃
        · rw [h₃]
          exact h₁.fst
        · injection mem_unique h₁ (al _ h₃)
      cases e : (p m).get pm
      · suffices ∀ᵉ k ≤ m, false ∈ p k from IH _ ⟨rfl, this⟩ fun n h => this _ (le_of_lt_succ h)
        intro n h
        rcases h.lt_or_eq_dec with h | h
        · exact al _ h
        · rw [h]
          exact ⟨_, e⟩
      · exact ⟨m, ⟨_, e⟩, al⟩)

end Rfind

/-- Find the smallest `n` satisfying `p n`, where all `p k` for `k < n` are defined as false.
Returns a `Part`. -/
def rfind (p : ℕ →. Bool) : Part ℕ :=
  ⟨_, fun h => (rfindX p h).1⟩

theorem rfind_spec {p : ℕ →. Bool} {n : ℕ} (h : n ∈ rfind p) : true ∈ p n :=
  h.snd ▸ (rfindX p h.fst).2.1

theorem rfind_min {p : ℕ →. Bool} {n : ℕ} (h : n ∈ rfind p) : ∀ {m : ℕ}, m < n → false ∈ p m :=
  @(h.snd ▸ @((rfindX p h.fst).2.2))

@[simp]
theorem rfind_dom {p : ℕ →. Bool} :
    (rfind p).Dom ↔ ∃ n, true ∈ p n ∧ ∀ {m : ℕ}, m < n → (p m).Dom :=
  Iff.rfl

theorem rfind_dom' {p : ℕ →. Bool} :
    (rfind p).Dom ↔ ∃ n, true ∈ p n ∧ ∀ {m : ℕ}, m ≤ n → (p m).Dom :=
  exists_congr fun _ =>
    and_congr_right fun pn =>
      ⟨fun H _ h => (Decidable.eq_or_lt_of_le h).elim (fun e => e.symm ▸ pn.fst) (H _), fun H _ h =>
        H (le_of_lt h)⟩

@[simp]
theorem mem_rfind {p : ℕ →. Bool} {n : ℕ} :
    n ∈ rfind p ↔ true ∈ p n ∧ ∀ {m : ℕ}, m < n → false ∈ p m :=
  ⟨fun h => ⟨rfind_spec h, @rfind_min _ _ h⟩, fun ⟨h₁, h₂⟩ => by
    let ⟨m, hm⟩ := dom_iff_mem.1 <| (@rfind_dom p).2 ⟨_, h₁, fun {m} mn => (h₂ mn).fst⟩
    rcases lt_trichotomy m n with (h | h | h)
    · injection mem_unique (h₂ h) (rfind_spec hm)
    · rwa [← h]
    · injection mem_unique h₁ (rfind_min hm h)⟩

theorem rfind_min' {p : ℕ → Bool} {m : ℕ} (pm : p m) : ∃ n ∈ rfind p, n ≤ m :=
  have : true ∈ (p : ℕ →. Bool) m := ⟨trivial, pm⟩
  let ⟨n, hn⟩ := dom_iff_mem.1 <| (@rfind_dom p).2 ⟨m, this, fun {_} _ => ⟨⟩⟩
  ⟨n, hn, not_lt.1 fun h => by injection mem_unique this (rfind_min hn h)⟩

theorem rfind_zero_none (p : ℕ →. Bool) (p0 : p 0 = Part.none) : rfind p = Part.none :=
  eq_none_iff.2 fun _ h =>
    let ⟨_, _, h₂⟩ := rfind_dom'.1 h.fst
    (p0 ▸ h₂ (zero_le _) : (@Part.none Bool).Dom)

/-- Find the smallest `n` satisfying `f n`, where all `f k` for `k < n` are defined as false.
Returns a `Part`. -/
def rfindOpt {α} (f : ℕ → Option α) : Part α :=
  (rfind fun n => (f n).isSome).bind fun n => f n

theorem rfindOpt_spec {α} {f : ℕ → Option α} {a} (h : a ∈ rfindOpt f) : ∃ n, a ∈ f n :=
  let ⟨n, _, h₂⟩ := mem_bind_iff.1 h
  ⟨n, mem_coe.1 h₂⟩

theorem rfindOpt_dom {α} {f : ℕ → Option α} : (rfindOpt f).Dom ↔ ∃ n a, a ∈ f n :=
  ⟨fun h => (rfindOpt_spec ⟨h, rfl⟩).imp fun _ h => ⟨_, h⟩, fun h => by
    have h' : ∃ n, (f n).isSome := h.imp fun n => Option.isSome_iff_exists.2
    have s := Nat.find_spec h'
    have fd : (rfind fun n => (f n).isSome).Dom :=
      ⟨Nat.find h', by simpa using s.symm, fun _ _ => trivial⟩
    refine ⟨fd, ?_⟩
    have := rfind_spec (get_mem fd)
    simpa using this⟩

theorem rfindOpt_mono {α} {f : ℕ → Option α} (H : ∀ {a m n}, m ≤ n → a ∈ f m → a ∈ f n) {a} :
    a ∈ rfindOpt f ↔ ∃ n, a ∈ f n :=
  ⟨rfindOpt_spec, fun ⟨n, h⟩ => by
    have h' := rfindOpt_dom.2 ⟨_, _, h⟩
    obtain ⟨k, hk⟩ := rfindOpt_spec ⟨h', rfl⟩
    have := (H (le_max_left _ _) h).symm.trans (H (le_max_right _ _) hk)
    simp at this; simp [this, get_mem]⟩

/-- `Nat.Partrec f` means that the partial function `f : ℕ →. ℕ` is partially recursive. -/
protected inductive Partrec : (ℕ →. ℕ) → Prop
  | zero : Nat.Partrec (pure 0)
  | succ : Nat.Partrec succ
  | left : Nat.Partrec ↑fun n : ℕ => n.unpair.1
  | right : Nat.Partrec ↑fun n : ℕ => n.unpair.2
  | pair {f g} : Nat.Partrec f → Nat.Partrec g → Nat.Partrec fun n => pair <$> f n <*> g n
  | comp {f g} : Nat.Partrec f → Nat.Partrec g → Nat.Partrec fun n => g n >>= f
  | prec {f g} : Nat.Partrec f → Nat.Partrec g → Nat.Partrec (unpaired fun a n =>
      n.rec (f a) fun y IH => do let i ← IH; g (pair a (pair y i)))
  | rfind {f} : Nat.Partrec f →
    Nat.Partrec fun a => rfind fun n => (fun m => m = 0) <$> f (pair a n)

namespace Partrec

theorem of_eq {f g : ℕ →. ℕ} (hf : Nat.Partrec f) (H : ∀ n, f n = g n) : Nat.Partrec g :=
  (funext H : f = g) ▸ hf

theorem of_eq_tot {f : ℕ →. ℕ} {g : ℕ → ℕ} (hf : Nat.Partrec f) (H : ∀ n, g n ∈ f n) :
    Nat.Partrec g :=
  hf.of_eq fun n => eq_some_iff.2 (H n)

set_option backward.isDefEq.respectTransparency false in
theorem of_primrec {f : ℕ → ℕ} (hf : Nat.Primrec f) : Nat.Partrec f := by
  induction hf with
  | zero => exact zero
  | succ => exact succ
  | left => exact left
  | right => exact right
  | pair _ _ pf pg =>
    refine (pf.pair pg).of_eq_tot fun n => ?_
    simp [Seq.seq]
  | comp _ _ pf pg =>
    refine (pf.comp pg).of_eq_tot fun n => (by simp)
  | prec _ _ pf pg =>
    refine (pf.prec pg).of_eq_tot fun n => ?_
    simp only [unpaired, PFun.coe_val, bind_eq_bind]
    induction n.unpair.2 with
    | zero => simp
    | succ m IH =>
      simp only [mem_bind_iff, mem_some_iff]
      exact ⟨_, IH, rfl⟩

protected theorem some : Nat.Partrec some :=
  of_primrec Primrec.id

set_option backward.isDefEq.respectTransparency false in
theorem none : Nat.Partrec fun _ => none :=
  (of_primrec (Nat.Primrec.const 1)).rfind.of_eq fun _ =>
    eq_none_iff.2 fun _ ⟨h, _⟩ => by simp at h

theorem prec' {f g h} (hf : Nat.Partrec f) (hg : Nat.Partrec g) (hh : Nat.Partrec h) :
    Nat.Partrec fun a => (f a).bind fun n => n.rec (g a)
      fun y IH => do {let i ← IH; h (Nat.pair a (Nat.pair y i))} :=
  ((prec hg hh).comp (pair Partrec.some hf)).of_eq fun a =>
    ext fun s => by simp [Seq.seq]

set_option backward.isDefEq.respectTransparency false in
theorem ppred : Nat.Partrec fun n => ppred n :=
  have : Primrec₂ fun n m => if n = Nat.succ m then 0 else 1 :=
    (Primrec.ite
      (@PrimrecRel.comp _ _ _ _ _ _ _ _ _
        Primrec.eq Primrec.fst (_root_.Primrec.succ.comp Primrec.snd))
      (_root_.Primrec.const 0) (_root_.Primrec.const 1)).to₂
  (of_primrec (Primrec₂.unpaired'.2 this)).rfind.of_eq fun n => by
    cases n
    · exact eq_none_iff.2 (by simp)
    · exact eq_some_iff.2 (by simp; lia)

end Partrec

end Nat

/-- Partially recursive partial functions `α → σ` between `Primcodable` types -/
def Partrec {α σ} [Primcodable α] [Primcodable σ] (f : α →. σ) :=
  Nat.Partrec fun n => Part.bind (decode (α := α) n) fun a => (f a).map encode

/-- Partially recursive partial functions `α → β → σ` between `Primcodable` types -/
def Partrec₂ {α β σ} [Primcodable α] [Primcodable β] [Primcodable σ] (f : α → β →. σ) :=
  Partrec fun p : α × β => f p.1 p.2

/-- Computable functions `α → σ` between `Primcodable` types:
  a function is computable if and only if it is partially recursive (as a partial function) -/
@[wikidata Q1148456]
def Computable {α σ} [Primcodable α] [Primcodable σ] (f : α → σ) :=
  Partrec (f : α →. σ)

/-- Computable functions `α → β → σ` between `Primcodable` types -/
def Computable₂ {α β σ} [Primcodable α] [Primcodable β] [Primcodable σ] (f : α → β → σ) :=
  Computable fun p : α × β => f p.1 p.2

theorem Primrec.to_comp {α σ} [Primcodable α] [Primcodable σ] {f : α → σ} (hf : Primrec f) :
    Computable f :=
  (Nat.Partrec.ppred.comp (Nat.Partrec.of_primrec hf)).of_eq fun n => by
    simp; cases decode (α := α) n <;> simp

nonrec theorem Primrec₂.to_comp {α β σ} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → β → σ} (hf : Primrec₂ f) : Computable₂ f :=
  hf.to_comp

protected theorem Computable.partrec {α σ} [Primcodable α] [Primcodable σ] {f : α → σ}
    (hf : Computable f) : Partrec (f : α →. σ) :=
  hf

protected theorem Computable₂.partrec₂ {α β σ} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → β → σ} (hf : Computable₂ f) : Partrec₂ fun a => (f a : β →. σ) :=
  hf

namespace Computable

variable {α : Type*} {β : Type*} {γ : Type*} {σ : Type*}
variable [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

theorem of_eq {f g : α → σ} (hf : Computable f) (H : ∀ n, f n = g n) : Computable g :=
  (funext H : f = g) ▸ hf

theorem const (s : σ) : Computable fun _ : α => s :=
  (Primrec.const _).to_comp

theorem ofOption {f : α → Option β} (hf : Computable f) : Partrec fun a => (f a : Part β) :=
  (Nat.Partrec.ppred.comp hf).of_eq fun n => by
    rcases decode (α := α) n with - | a <;> simp
    cases f a <;> simp

theorem to₂ {f : α × β → σ} (hf : Computable f) : Computable₂ fun a b => f (a, b) :=
  hf.of_eq fun ⟨_, _⟩ => rfl

protected theorem id : Computable (@id α) :=
  Primrec.id.to_comp

theorem fst : Computable (@Prod.fst α β) :=
  Primrec.fst.to_comp

theorem snd : Computable (@Prod.snd α β) :=
  Primrec.snd.to_comp

nonrec theorem pair {f : α → β} {g : α → γ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => (f a, g a) :=
  (hf.pair hg).of_eq fun n => by cases decode (α := α) n <;> simp [Seq.seq]

theorem unpair : Computable Nat.unpair :=
  Primrec.unpair.to_comp

theorem succ : Computable Nat.succ :=
  Primrec.succ.to_comp

theorem pred : Computable Nat.pred :=
  Primrec.pred.to_comp

theorem nat_bodd : Computable Nat.bodd :=
  Primrec.nat_bodd.to_comp

theorem nat_div2 : Computable Nat.div2 :=
  Primrec.nat_div2.to_comp

theorem sumInl : Computable (@Sum.inl α β) :=
  Primrec.sumInl.to_comp

theorem sumInr : Computable (@Sum.inr α β) :=
  Primrec.sumInr.to_comp

theorem list_cons : Computable₂ (@List.cons α) :=
  Primrec.list_cons.to_comp

theorem list_reverse : Computable (@List.reverse α) :=
  Primrec.list_reverse.to_comp

theorem list_getElem? : Computable₂ ((·[·]? : List α → ℕ → Option α)) :=
  Primrec.list_getElem?.to_comp

theorem list_append : Computable₂ ((· ++ ·) : List α → List α → List α) :=
  Primrec.list_append.to_comp

theorem list_concat : Computable₂ fun l (a : α) => l ++ [a] :=
  Primrec.list_concat.to_comp

theorem list_length : Computable (@List.length α) :=
  Primrec.list_length.to_comp

theorem vector_cons {n} : Computable₂ (@List.Vector.cons α n) :=
  Primrec.vector_cons.to_comp

theorem vector_toList {n} : Computable (@List.Vector.toList α n) :=
  Primrec.vector_toList.to_comp

theorem vector_length {n} : Computable (@List.Vector.length α n) :=
  Primrec.vector_length.to_comp

theorem vector_head {n} : Computable (@List.Vector.head α n) :=
  Primrec.vector_head.to_comp

theorem vector_tail {n} : Computable (@List.Vector.tail α n) :=
  Primrec.vector_tail.to_comp

theorem vector_get {n} : Computable₂ (@List.Vector.get α n) :=
  Primrec.vector_get.to_comp

theorem vector_ofFn' {n} : Computable (@List.Vector.ofFn α n) :=
  Primrec.vector_ofFn'.to_comp

theorem fin_app {n} : Computable₂ (@id (Fin n → σ)) :=
  Primrec.fin_app.to_comp

protected theorem encode : Computable (@encode α _) :=
  Primrec.encode.to_comp

protected theorem decode : Computable (decode (α := α)) :=
  Primrec.decode.to_comp

protected theorem ofNat (α) [Denumerable α] : Computable (ofNat α) :=
  (Primrec.ofNat _).to_comp

theorem encode_iff {f : α → σ} : (Computable fun a => encode (f a)) ↔ Computable f :=
  Iff.rfl

theorem option_some : Computable (@Option.some α) :=
  Primrec.option_some.to_comp

end Computable

namespace Partrec

variable {α : Type*} {β : Type*} {σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]

open Computable

theorem of_eq {f g : α →. σ} (hf : Partrec f) (H : ∀ n, f n = g n) : Partrec g :=
  (funext H : f = g) ▸ hf

theorem of_eq_tot {f : α →. σ} {g : α → σ} (hf : Partrec f) (H : ∀ n, g n ∈ f n) : Computable g :=
  hf.of_eq fun a => eq_some_iff.2 (H a)

theorem none : Partrec fun _ : α => @Part.none σ :=
  Nat.Partrec.none.of_eq fun n => by cases decode (α := α) n <;> simp

protected theorem some : Partrec (@Part.some α) :=
  Computable.id

theorem _root_.Decidable.Partrec.const' (s : Part σ) [Decidable s.Dom] : Partrec fun _ : α => s :=
  (Computable.ofOption (const (toOption s))).of_eq fun _ => of_toOption s

theorem const' (s : Part σ) : Partrec fun _ : α => s :=
  haveI := Classical.dec s.Dom
  Decidable.Partrec.const' s

set_option backward.isDefEq.respectTransparency false in
protected theorem bind {f : α →. β} {g : α → β →. σ} (hf : Partrec f) (hg : Partrec₂ g) :
    Partrec fun a => (f a).bind (g a) :=
  (hg.comp (Nat.Partrec.some.pair hf)).of_eq fun n => by
    rcases e : decode (α := α) n <;> simp [Seq.seq, e, encodek]

theorem map {f : α →. β} {g : α → β → σ} (hf : Partrec f) (hg : Computable₂ g) :
    Partrec fun a => (f a).map (g a) := by
  simpa [bind_some_eq_map] using Partrec.bind (g := fun a x => some (g a x)) hf hg

theorem to₂ {f : α × β →. σ} (hf : Partrec f) : Partrec₂ fun a b => f (a, b) :=
  hf.of_eq fun ⟨_, _⟩ => rfl

theorem nat_rec {f : α → ℕ} {g : α →. σ} {h : α → ℕ × σ →. σ} (hf : Computable f) (hg : Partrec g)
    (hh : Partrec₂ h) : Partrec fun a => (f a).rec (g a) fun y IH => IH.bind fun i => h a (y, i) :=
  (Nat.Partrec.prec' hf hg hh).of_eq fun n => by
    rcases e : decode (α := α) n with - | a
    · simp
    · simp only [coe_some, PFun.coe_val, bind_some]
      induction f a <;> simp_all

nonrec theorem comp {f : β →. σ} {g : α → β} (hf : Partrec f) (hg : Computable g) :
    Partrec fun a => f (g a) :=
  (hf.comp hg).of_eq fun n => by
    simp only [PFun.coe_val, map_some, bind_eq_bind]
    rcases e : decode (α := α) n with - | a <;> simp [encodek]

theorem nat_iff {f : ℕ →. ℕ} : Partrec f ↔ Nat.Partrec f := by simp [Partrec, map_id']

theorem map_encode_iff {f : α →. σ} : (Partrec fun a => (f a).map encode) ↔ Partrec f :=
  Iff.rfl

end Partrec

namespace Partrec₂

variable {α : Type*} {β : Type*} {γ : Type*} {δ : Type*} {σ : Type*}
variable [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ] [Primcodable σ]

theorem unpaired {f : ℕ → ℕ →. α} : Partrec (Nat.unpaired f) ↔ Partrec₂ f :=
  ⟨fun h => by simpa using! Partrec.comp (g := fun p : ℕ × ℕ => (p.1, p.2)) h Primrec₂.pair.to_comp,
    fun h => h.comp Primrec.unpair.to_comp⟩

theorem unpaired' {f : ℕ → ℕ →. ℕ} : Nat.Partrec (Nat.unpaired f) ↔ Partrec₂ f :=
  Partrec.nat_iff.symm.trans unpaired

nonrec theorem comp {f : β → γ →. σ} {g : α → β} {h : α → γ} (hf : Partrec₂ f) (hg : Computable g)
    (hh : Computable h) : Partrec fun a => f (g a) (h a) :=
  hf.comp (hg.pair hh)

theorem comp₂ {f : γ → δ →. σ} {g : α → β → γ} {h : α → β → δ} (hf : Partrec₂ f)
    (hg : Computable₂ g) (hh : Computable₂ h) : Partrec₂ fun a b => f (g a b) (h a b) :=
  hf.comp hg hh

end Partrec₂

namespace Computable

variable {α : Type*} {β : Type*} {γ : Type*} {σ : Type*}
variable [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

nonrec theorem comp {f : β → σ} {g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f (g a) :=
  hf.comp hg

theorem comp₂ {f : γ → σ} {g : α → β → γ} (hf : Computable f) (hg : Computable₂ g) :
    Computable₂ fun a b => f (g a b) :=
  hf.comp hg

end Computable

namespace Computable₂

variable {α : Type*} {β : Type*} {γ : Type*} {δ : Type*} {σ : Type*}
variable [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ] [Primcodable σ]

theorem mk {f : α → β → σ} (hf : Computable fun p : α × β => f p.1 p.2) : Computable₂ f := hf

nonrec theorem comp {f : β → γ → σ} {g : α → β} {h : α → γ} (hf : Computable₂ f)
    (hg : Computable g) (hh : Computable h) : Computable fun a => f (g a) (h a) :=
  hf.comp (hg.pair hh)

theorem comp₂ {f : γ → δ → σ} {g : α → β → γ} {h : α → β → δ} (hf : Computable₂ f)
    (hg : Computable₂ g) (hh : Computable₂ h) : Computable₂ fun a b => f (g a b) (h a b) :=
  hf.comp hg hh

end Computable₂

namespace Partrec

variable {α : Type*} {σ : Type*} [Primcodable α] [Primcodable σ]

open Computable

set_option backward.isDefEq.respectTransparency false in
theorem rfind {p : α → ℕ →. Bool} (hp : Partrec₂ p) : Partrec fun a => Nat.rfind (p a) :=
  (Nat.Partrec.rfind <|
        hp.map ((Primrec.dom_bool fun b => cond b 0 1).comp Primrec.snd).to₂.to_comp).of_eq
    fun n => by
    rcases e : decode (α := α) n <;> simp [e, Nat.rfind_zero_none, map_map, map_id']

theorem rfindOpt {f : α → ℕ → Option σ} (hf : Computable₂ f) :
    Partrec fun a => Nat.rfindOpt (f a) :=
  (rfind (Primrec.option_isSome.to_comp.comp hf).partrec.to₂).bind (ofOption hf)

theorem nat_casesOn_right {f : α → ℕ} {g : α → σ} {h : α → ℕ →. σ} (hf : Computable f)
    (hg : Computable g) (hh : Partrec₂ h) : Partrec fun a => (f a).casesOn (some (g a)) (h a) :=
  (nat_rec hf hg (hh.comp fst (pred.comp <| hf.comp fst)).to₂).of_eq fun a => by
    simp only [PFun.coe_val, Nat.pred_eq_sub_one]
    rcases f a with - | n
    · simp
    · refine ext fun b => ⟨fun H => ?_, fun H => ?_⟩
      · rcases mem_bind_iff.1 H with ⟨c, _, h₂⟩
        exact h₂
      · have : ∀ m, (Nat.rec (motive := fun _ => Part σ)
            (Part.some (g a)) (fun y IH => IH.bind fun _ => h a n) m).Dom := by
          intro m
          induction m <;> simp [*, H.fst]
        exact ⟨⟨this n, H.fst⟩, H.snd⟩

theorem bind_decode₂_iff {f : α →. σ} :
    Partrec f ↔ Nat.Partrec fun n => Part.bind (decode₂ α n) fun a => (f a).map encode :=
  ⟨fun hf =>
    nat_iff.1 <|
      (Computable.ofOption Primrec.decode₂.to_comp).bind <|
        (map hf (Computable.encode.comp snd).to₂).comp snd,
    fun h =>
    map_encode_iff.1 <| by simpa [encodek₂] using (nat_iff.2 h).comp (@Computable.encode α _)⟩

theorem vector_mOfFn :
    ∀ {n} {f : Fin n → α →. σ},
      (∀ i, Partrec (f i)) → Partrec fun a : α => Vector.mOfFn fun i => f i a
  | 0, _, _ => const _
  | n + 1, f, hf => by
    simp only [Vector.mOfFn, pure_eq_some, bind_eq_bind]
    exact
      (hf 0).bind
        (Partrec.bind ((vector_mOfFn fun i => hf i.succ).comp fst)
          (Primrec.vector_cons.to_comp.comp (snd.comp fst) snd))

end Partrec

@[simp]
theorem Vector.mOfFn_part_some {α n} :
    ∀ f : Fin n → α,
      (List.Vector.mOfFn fun i => Part.some (f i)) = Part.some (List.Vector.ofFn f) :=
  Vector.mOfFn_pure

namespace Computable

variable {α : Type*} {β : Type*} {γ : Type*} {σ : Type*}
variable [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

theorem option_some_iff {f : α → σ} : (Computable fun a => Option.some (f a)) ↔ Computable f :=
  ⟨fun h => encode_iff.1 <| Primrec.pred.to_comp.comp <| encode_iff.2 h, option_some.comp⟩

set_option backward.isDefEq.respectTransparency false in
theorem bind_decode_iff {f : α → β → Option σ} :
    (Computable₂ fun a n => (decode (α := β) n).bind (f a)) ↔ Computable₂ f :=
  ⟨fun hf =>
    Nat.Partrec.of_eq
      (((Partrec.nat_iff.2
        (Nat.Partrec.ppred.comp <| Nat.Partrec.of_primrec <| Primcodable.prim (α := β))).comp
            snd).bind
        (Computable.comp hf fst).to₂.partrec₂)
      fun n => by
        simp only [decode_prod_val, decode_nat, Option.map_some, PFun.coe_val, bind_eq_bind,
          bind_some, Part.map_bind, map_some]
        cases decode (α := α) n.unpair.1 <;> simp
        cases decode (α := β) n.unpair.2 <;> simp,
    fun hf => by
    have :
      Partrec fun a : α × ℕ =>
        (encode (decode (α := β) a.2)).casesOn (some Option.none)
          fun n => Part.map (f a.1) (decode (α := β) n) :=
      Partrec.nat_casesOn_right
        (h := fun (a : α × ℕ) (n : ℕ) ↦ map (fun b ↦ f a.1 b) (Part.ofOption (decode n)))
        (Primrec.encdec.to_comp.comp snd) (const Option.none)
        ((ofOption (Computable.decode.comp snd)).map (hf.comp (fst.comp <| fst.comp fst) snd).to₂)
    refine this.of_eq fun a => ?_
    simp; cases decode (α := β) a.2 <;> simp [encodek]⟩

theorem map_decode_iff {f : α → β → σ} :
    (Computable₂ fun a n => (decode (α := β) n).map (f a)) ↔ Computable₂ f := by
  convert! (bind_decode_iff (f := fun a => Option.some ∘ f a)).trans option_some_iff
  apply Option.map_eq_bind

theorem nat_rec {f : α → ℕ} {g : α → σ} {h : α → ℕ × σ → σ} (hf : Computable f) (hg : Computable g)
    (hh : Computable₂ h) :
    Computable fun a => Nat.rec (motive := fun _ => σ) (g a) (fun y IH => h a (y, IH)) (f a) :=
  (Partrec.nat_rec hf hg hh.partrec₂).of_eq fun a => by simp; induction f a <;> simp [*]

theorem nat_casesOn {f : α → ℕ} {g : α → σ} {h : α → ℕ → σ} (hf : Computable f) (hg : Computable g)
    (hh : Computable₂ h) :
    Computable fun a => Nat.casesOn (motive := fun _ => σ) (f a) (g a) (h a) :=
  nat_rec hf hg (hh.comp fst <| fst.comp snd).to₂

theorem cond {c : α → Bool} {f : α → σ} {g : α → σ} (hc : Computable c) (hf : Computable f)
    (hg : Computable g) : Computable fun a => cond (c a) (f a) (g a) :=
  (nat_casesOn (encode_iff.2 hc) hg (hf.comp fst).to₂).of_eq fun a => by cases c a <;> rfl

theorem option_casesOn {o : α → Option β} {f : α → σ} {g : α → β → σ} (ho : Computable o)
    (hf : Computable f) (hg : Computable₂ g) :
    @Computable _ σ _ _ fun a => Option.casesOn (o a) (f a) (g a) :=
  option_some_iff.1 <|
    (nat_casesOn (encode_iff.2 ho) (option_some_iff.2 hf) (map_decode_iff.2 hg)).of_eq fun a => by
      cases o a <;> simp [encodek]

theorem option_bind {f : α → Option β} {g : α → β → Option σ} (hf : Computable f)
    (hg : Computable₂ g) : Computable fun a => (f a).bind (g a) :=
  (option_casesOn hf (const Option.none) hg).of_eq fun a => by cases f a <;> rfl

theorem option_map {f : α → Option β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a => (f a).map (g a) := by
  convert! option_bind hf (option_some.comp₂ hg)
  apply Option.map_eq_bind

theorem option_getD {f : α → Option β} {g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable fun a => (f a).getD (g a) :=
  (Computable.option_casesOn hf hg (show Computable₂ fun _ b => b from Computable.snd)).of_eq
    fun a => by cases f a <;> rfl

theorem subtype_mk {f : α → β} {p : β → Prop} [DecidablePred p] {h : ∀ a, p (f a)}
    (hp : PrimrecPred p) (hf : Computable f) :
    @Computable _ _ _ (Primcodable.subtype hp) fun a => (⟨f a, h a⟩ : Subtype p) :=
  hf

theorem sumCasesOn {f : α → β ⊕ γ} {g : α → β → σ} {h : α → γ → σ} (hf : Computable f)
    (hg : Computable₂ g) (hh : Computable₂ h) :
    @Computable _ σ _ _ fun a => Sum.casesOn (f a) (g a) (h a) :=
  option_some_iff.1 <|
    (cond (nat_bodd.comp <| encode_iff.2 hf)
          (option_map (Computable.decode.comp <| nat_div2.comp <| encode_iff.2 hf) hh)
          (option_map (Computable.decode.comp <| nat_div2.comp <| encode_iff.2 hf) hg)).of_eq
      fun a => by
        rcases f a with b | c <;> simp [Nat.div2_val]

theorem nat_strong_rec (f : α → ℕ → σ) {g : α → List σ → Option σ} (hg : Computable₂ g)
    (H : ∀ a n, g a ((List.range n).map (f a)) = Option.some (f a n)) : Computable₂ f :=
  suffices Computable₂ fun a n => (List.range n).map (f a) from
    option_some_iff.1 <|
      (list_getElem?.comp (this.comp fst (succ.comp snd)) snd).to₂.of_eq fun a => by
        simp
  option_some_iff.1 <|
    (nat_rec snd (const (Option.some []))
          (to₂ <|
            option_bind (snd.comp snd) <|
              to₂ <|
                option_map (hg.comp (fst.comp <| fst.comp fst) snd)
                  (to₂ <| list_concat.comp (snd.comp fst) snd))).of_eq
      fun a => by
      induction a.2 with
      | zero => rfl
      | succ n IH => simp [IH, H, List.range_succ]

theorem list_ofFn :
    ∀ {n} {f : Fin n → α → σ},
      (∀ i, Computable (f i)) → Computable fun a => List.ofFn fun i => f i a
  | 0, _, _ => by
    simp only [List.ofFn_zero]
    exact const []
  | n + 1, f, hf => by
    simp only [List.ofFn_succ]
    exact list_cons.comp (hf 0) (list_ofFn fun i => hf i.succ)

theorem vector_ofFn {n} {f : Fin n → α → σ} (hf : ∀ i, Computable (f i)) :
    Computable fun a => List.Vector.ofFn fun i => f i a :=
  (Partrec.vector_mOfFn hf).of_eq fun a => by simp

end Computable

namespace Partrec

variable {α : Type*} {β : Type*} {γ : Type*} {σ : Type*}
variable [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

open Computable

theorem option_some_iff {f : α →. σ} : (Partrec fun a => (f a).map Option.some) ↔ Partrec f :=
  ⟨fun h => (Nat.Partrec.ppred.comp h).of_eq fun n => by simp [Part.bind_assoc, bind_some_eq_map],
    fun hf => hf.map (option_some.comp snd).to₂⟩

set_option backward.isDefEq.respectTransparency false in
theorem optionCasesOn_right {o : α → Option β} {f : α → σ} {g : α → β →. σ} (ho : Computable o)
    (hf : Computable f) (hg : Partrec₂ g) :
    @Partrec _ σ _ _ fun a => Option.casesOn (o a) (Part.some (f a)) (g a) :=
  have :
    Partrec fun a : α =>
      Nat.casesOn (encode (o a)) (Part.some (f a)) (fun n => Part.bind (decode (α := β) n) (g a)) :=
    nat_casesOn_right (h := fun a n ↦ Part.bind (ofOption (decode n)) fun b ↦ g a b)
      (encode_iff.2 ho) hf.partrec <|
        ((@Computable.decode β _).comp snd).ofOption.bind (hg.comp (fst.comp fst) snd).to₂
  this.of_eq fun a => by rcases o a with - | b <;> simp [encodek]

theorem sumCasesOn_right {f : α → β ⊕ γ} {g : α → β → σ} {h : α → γ →. σ} (hf : Computable f)
    (hg : Computable₂ g) (hh : Partrec₂ h) :
    @Partrec _ σ _ _ fun a => Sum.casesOn (f a) (fun b => Part.some (g a b)) (h a) :=
  have :
    Partrec fun a =>
      (Option.casesOn (Sum.casesOn (f a) (fun _ => Option.none) Option.some : Option γ)
          (some (Sum.casesOn (f a) (fun b => some (g a b)) fun _ => Option.none)) fun c =>
          (h a c).map Option.some :
        Part (Option σ)) :=
    optionCasesOn_right (g := fun a n => Part.map Option.some (h a n))
      (sumCasesOn hf (const Option.none).to₂ (option_some.comp snd).to₂)
      (sumCasesOn (g := fun a n => Option.some (g a n)) hf (option_some.comp hg)
        (const Option.none).to₂)
      (option_some_iff.2 hh)
  option_some_iff.1 <| this.of_eq fun a => by cases f a <;> simp

theorem sumCasesOn_left {f : α → β ⊕ γ} {g : α → β →. σ} {h : α → γ → σ} (hf : Computable f)
    (hg : Partrec₂ g) (hh : Computable₂ h) :
    @Partrec _ σ _ _ fun a => Sum.casesOn (f a) (g a) fun c => Part.some (h a c) :=
  (sumCasesOn_right (sumCasesOn hf (sumInr.comp snd).to₂ (sumInl.comp snd).to₂) hh hg).of_eq
    fun a => by cases f a <;> simp

theorem fix_aux {α σ} (f : α →. σ ⊕ α) (a : α) (b : σ) :
    let F : α → ℕ →. σ ⊕ α := fun a n =>
      n.rec (some (Sum.inr a)) fun _ IH => IH.bind fun s => Sum.casesOn s (fun _ => Part.some s) f
    (∃ n : ℕ,
        ((∃ b' : σ, Sum.inl b' ∈ F a n) ∧ ∀ {m : ℕ}, m < n → ∃ b : α, Sum.inr b ∈ F a m) ∧
          Sum.inl b ∈ F a n) ↔
      b ∈ PFun.fix f a := by
  intro F; refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨n, ⟨_x, h₁⟩, h₂⟩
    have : ∀ m a', Sum.inr a' ∈ F a m → b ∈ PFun.fix f a' → b ∈ PFun.fix f a := by
      intro m a' am ba
      induction m generalizing a' with simp [F] at am
      | zero => rwa [← am]
      | succ m IH =>
        rcases am with ⟨a₂, am₂, fa₂⟩
        exact IH _ am₂ (PFun.mem_fix_iff.2 (Or.inr ⟨_, fa₂, ba⟩))
    cases n <;> simp [F] at h₂
    #adaptation_note /-- Before https://github.com/leanprover/lean4/pull/13166
    (replacing grind's canonicalizer with a type-directed normalizer), `grind` closed this goal
    without the `obtain`/`specialize`. It is not yet clear whether this is due to defeq abuse
    in Mathlib or a problem in the new canonicalizer; a minimization would help. The original
    proof was:
    ```
    have := h₁ (Nat.lt_succ_self _)
    grind [mem_unique, PFun.mem_fix_iff]
    ```
    -/
    obtain ⟨c, hc⟩ := h₁ (Nat.lt_succ_self _)
    specialize this _ _ hc
    grind [mem_unique, PFun.mem_fix_iff]
  · suffices ∀ a', b ∈ PFun.fix f a' → ∀ k, Sum.inr a' ∈ F a k →
        ∃ n, Sum.inl b ∈ F a n ∧ ∀ m < n, k ≤ m → ∃ a₂, Sum.inr a₂ ∈ F a m by
      rcases this _ h 0 (by simp [F]) with ⟨n, hn₁, hn₂⟩
      exact ⟨_, ⟨⟨_, hn₁⟩, fun {m} mn => hn₂ m mn (Nat.zero_le _)⟩, hn₁⟩
    intro a₁ h₁
    apply @PFun.fixInduction _ _ _ _ _ _ h₁
    intro a₂ h₂ IH k hk
    rcases PFun.mem_fix_iff.1 h₂ with (h₂ | ⟨a₃, am₃, _⟩)
    · refine ⟨k.succ, ?_, fun m mk km => ⟨a₂, ?_⟩⟩
      · simpa [F] using Or.inr ⟨_, hk, h₂⟩
      · rwa [le_antisymm (Nat.le_of_lt_succ mk) km]
    · rcases IH _ am₃ k.succ (by simpa [F] using ⟨_, hk, am₃⟩) with ⟨n, hn₁, hn₂⟩
      #adaptation_note /-- Before https://github.com/leanprover/lean4/pull/13166
      (replacing grind's canonicalizer with a type-directed normalizer),
      the `clear_value F` was not required here. -/
      clear_value F
      grind

set_option backward.isDefEq.respectTransparency false in
theorem fix {f : α →. σ ⊕ α} (hf : Partrec f) : Partrec (PFun.fix f) := by
  let F : α → ℕ →. σ ⊕ α := fun a n =>
    n.rec (some (Sum.inr a)) fun _ IH => IH.bind fun s => Sum.casesOn s (fun _ => Part.some s) f
  have hF : Partrec₂ F :=
    Partrec.nat_rec snd (sumInr.comp fst).partrec
      (sumCasesOn_right (snd.comp snd) (snd.comp <| snd.comp fst).to₂ (hf.comp snd).to₂).to₂
  let p a n := @Part.map _ Bool (fun s => Sum.casesOn s (fun _ => true) fun _ => false) (F a n)
  have hp : Partrec₂ p :=
    hF.map ((sumCasesOn Computable.id (const true).to₂ (const false).to₂).comp snd).to₂
  exact ((Partrec.rfind hp).bind (hF.bind (sumCasesOn_right snd snd.to₂ none.to₂).to₂).to₂).of_eq
    fun a => ext fun b => by simpa [p] using fix_aux f _ _

end Partrec

end
section
/-
Copyright (c) 2025 Tanner Duve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tanner Duve, Elan Roth
-/


/-!
# Oracle computability

This file defines oracle computability using partial recursive functions.

## Main definitions

* `Nat.RecursiveIn O f`: A partial function `f : ℕ →. ℕ` is partial recursive given access to
  oracles in the set `O`.
* `RecursiveIn O f`: Lifts `Nat.RecursiveIn` to partial functions between `Primcodable` types.
* `ComputableIn O f`: A total function `f : α → σ` is computable given access to oracles in `O`.

## Main results

* `Nat.Partrec.recursiveIn`: Every partial recursive function is recursive in any oracle set.
* `partrec_iff_forall_recursiveIn_singleton`: A function is partial recursive iff it is recursive
  in every singleton oracle set.
* `recursiveIn_empty_iff`: Being recursive in the empty set is equivalent to being
  partial recursive.
* `RecursiveIn.mono`: Monotonicity of `RecursiveIn` with respect to oracle sets.

## Implementation notes

The type of partial functions recursive in a set of oracles `O` is the smallest type containing
the constant zero, the successor, left and right projections, each oracle `g ∈ O`,
and is closed under pairing, composition, primitive recursion, and μ-recursion.

## References

* [Piergiorgio Odifreddi,
  *Classical Recursion Theory: The Theory of Functions and Sets of Natural
  Numbers*][odifreddi1989]

## Tags

Computability, Oracle, Turing Degrees, Reducibility, Equivalence Relation
-/


open Encodable Primrec Nat.Partrec Part

variable {α β σ : Type*}

namespace Nat

/--
The type of partial functions recursive in a set of oracles `O` is the smallest type containing
the constant zero, the successor, left and right projections, each oracle `g ∈ O`,
and is closed under pairing, composition, primitive recursion, and μ-recursion.
-/
protected inductive RecursiveIn (O : Set (ℕ →. ℕ)) : (ℕ →. ℕ) → Prop
  | zero : Nat.RecursiveIn O fun _ => 0
  | succ : Nat.RecursiveIn O Nat.succ
  | left : Nat.RecursiveIn O fun n => (Nat.unpair n).1
  | right : Nat.RecursiveIn O fun n => (Nat.unpair n).2
  | oracle : ∀ g ∈ O, Nat.RecursiveIn O g
  | pair {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun n => (Nat.pair <$> f n <*> h n)
  | comp {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun n => h n >>= f
  | prec {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun p =>
        let (a, n) := Nat.unpair p
        n.rec (f a) fun y IH => do
          let i ← IH
          h (Nat.pair a (Nat.pair y i))
  | rfind {f : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) :
      Nat.RecursiveIn O fun a =>
        Nat.rfind fun n => (fun m => m = 0) <$> f (Nat.pair a n)

end Nat

/-- A partial function `f : α →. σ` between `Primcodable` types is recursive in a set of oracles
`O` if its encoding as a function `ℕ →. ℕ` is `Nat.RecursiveIn O`. -/
def RecursiveIn {α σ} [Primcodable α] [Primcodable σ] (O : Set (ℕ →. ℕ)) (f : α →. σ) : Prop :=
  Nat.RecursiveIn O fun n => Part.bind (decode (α := α) n) fun a => (f a).map encode

lemma RecursiveIn.iff_nat {f : ℕ →. ℕ} {O} : RecursiveIn O f ↔ Nat.RecursiveIn O f := by
  simp [RecursiveIn, Part.map_id']

/-- A binary partial function is recursive in `O` if the curried form is. -/
def RecursiveIn₂ {α β σ} [Primcodable α] [Primcodable β] [Primcodable σ]
    (O : Set (ℕ →. ℕ)) (f : α → β →. σ) : Prop :=
  RecursiveIn O (fun p : α × β => f p.1 p.2)

/-- A total function is computable in `O` if its constant lift is recursive in `O`. -/
def ComputableIn {α σ} [Primcodable α] [Primcodable σ] (O : Set (ℕ →. ℕ)) (f : α → σ) : Prop :=
  RecursiveIn O (fun a => Part.some (f a))

/-- A binary total function is computable in `O`. -/
def ComputableIn₂ {α β σ} [Primcodable α] [Primcodable β] [Primcodable σ]
    (O : Set (ℕ →. ℕ)) (f : α → β → σ) : Prop :=
  ComputableIn O (fun p : α × β => f p.1 p.2)

namespace Nat.RecursiveIn

variable {f g : ℕ →. ℕ}

theorem of_eq {O} (hf : Nat.RecursiveIn O f) (H : ∀ n, f n = g n) :
    Nat.RecursiveIn O g :=
  (funext H : f = g) ▸ hf

theorem of_eq_tot {g : ℕ → ℕ} {O} (hf : Nat.RecursiveIn O f)
    (H : ∀ n, g n ∈ f n) : Nat.RecursiveIn O g :=
  of_eq hf fun n => eq_some_iff.2 (H n)

/-- If every element of `O` is `Nat.RecursiveIn O'`, then any function which is
`Nat.RecursiveIn O` is also `Nat.RecursiveIn O'`. -/
theorem subst {O O'} {f : ℕ →. ℕ} (hf : Nat.RecursiveIn O f)
    (hO : ∀ g, g ∈ O → Nat.RecursiveIn O' g) : Nat.RecursiveIn O' f := by
  induction hf with
  | zero | succ | left | right => constructor!
  | oracle g hg => exact hO g hg
  | pair _ _ ihf ihg => exact .pair ihf ihg
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | prec _ _ ihf ihg => exact .prec ihf ihg
  | rfind _ ihf => exact .rfind ihf

/-- If every function in `O` is partial recursive,
then a function which is `Nat.RecursiveIn O` is also partial recursive. -/
theorem partrec_of_oracle {f : ℕ →. ℕ} {O}
    (hO : ∀ g ∈ O, Nat.Partrec g) (hf : Nat.RecursiveIn O f) : Nat.Partrec f := by
  induction hf with
  | zero | succ | left | right => constructor
  | oracle g gIn => exact hO g gIn
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂
  | prec _ _ ih₁ ih₂ => exact .prec ih₁ ih₂
  | rfind _ ih => exact .rfind ih

end Nat.RecursiveIn

/-- If a function is partial recursive, then it is recursive in every partial function. -/
lemma Nat.Partrec.recursiveIn {f : ℕ →. ℕ} {O} (pF : Nat.Partrec f) :
    Nat.RecursiveIn O f := by
  induction pF with
  | zero | succ | left | right => constructor!
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | comp _ _ ih₁ ih₂ => exact .comp ih₁ ih₂
  | prec _ _ ih₁ ih₂ => exact .prec ih₁ ih₂
  | rfind _ ih => exact .rfind ih

/-- If a partial function is partial recursive, then it is `RecursiveIn` any oracle set. -/
lemma Partrec.recursiveIn [Primcodable α] [Primcodable σ] {f : α →. σ} {O}
    (hf : Partrec f) : RecursiveIn O f :=
  Nat.Partrec.recursiveIn hf

theorem Nat.Primrec.recursiveIn {O} {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    Nat.RecursiveIn O (fun n => f n) :=
  Nat.Partrec.recursiveIn (Nat.Partrec.of_primrec hf)

theorem Computable.computableIn [Primcodable α] [Primcodable β] {f : α → β} {O}
    (hf : Computable f) : ComputableIn O f :=
  hf.partrec.recursiveIn

theorem Primrec.computableIn [Primcodable α] [Primcodable σ]
    {f : α → σ} {O} (hf : Primrec f) : ComputableIn O f :=
  (Primrec.to_comp hf).computableIn

nonrec theorem Primrec₂.computableIn₂ [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → β → σ} {O} (hf : Primrec₂ f) : ComputableIn₂ O f :=
  hf.computableIn

protected theorem ComputableIn.recursiveIn [Primcodable α] [Primcodable σ]
    {f : α → σ} {O} (hf : ComputableIn O f) :
    RecursiveIn O (fun a => Part.some (f a)) := hf

protected theorem ComputableIn₂.recursiveIn₂ [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → β → σ} {O} (hf : ComputableIn₂ O f) :
    RecursiveIn₂ O fun a => (f a : β →. σ) := hf

variable [Primcodable α] [Primcodable β] [Primcodable σ]
variable {f : α →. σ} {O : Set (ℕ →. ℕ)}

namespace RecursiveIn

lemma of_eq {f g : α →. σ} (hf : RecursiveIn O f)
    (H : ∀ x, f x = g x) : RecursiveIn O g :=
  (funext H : f = g) ▸ hf

lemma of_eq_tot {f : α →. σ} {g : α → σ}
    (hf : RecursiveIn O f) (H : ∀ n, g n ∈ f n) : RecursiveIn O (g : α →. σ) :=
  of_eq hf fun n => eq_some_iff.2 (H n)

lemma oracle : ∀ g ∈ O, RecursiveIn O g := by
  intro g hg; rw [iff_nat]; exact .oracle g hg

protected theorem some : RecursiveIn O (Part.some : α →. α) :=
  Partrec.some.recursiveIn

protected theorem none : RecursiveIn O (fun _ : α => (Part.none : Part σ)) :=
  Partrec.none.recursiveIn

/-- If every element of `O` is `RecursiveIn O'`, then any function which is
`RecursiveIn O` is also `RecursiveIn O'`. -/
theorem subst {O O'} {f : α →. σ} (hf : RecursiveIn O f)
    (hO : ∀ g, g ∈ O → RecursiveIn O' g) : RecursiveIn O' f :=
  Nat.RecursiveIn.subst hf (by simpa only [RecursiveIn.iff_nat] using hO)

/-- Monotonicity of `RecursiveIn` with respect to oracle sets. -/
@[gcongr]
theorem mono {O₁ O₂} (hsub : O₁ ⊆ O₂) (hf : RecursiveIn O₁ f) : RecursiveIn O₂ f :=
  hf.subst (fun g hg => .oracle g (hsub hg))

/-- If every function in `O` is partial recursive,
then a function which is `RecursiveIn O` is also partial recursive. -/
theorem partrec_of_oracle
    (hO : ∀ g ∈ O, Partrec g) (hf : RecursiveIn O f) : Partrec f :=
  Nat.RecursiveIn.partrec_of_oracle (by simpa only [Partrec.nat_iff] using hO) hf

/-- If a function is recursive in a constant partial function, then it is partial recursive. -/
lemma partrec_of_const {s} (hf : RecursiveIn {fun _ => s} f) : Partrec f :=
  hf.partrec_of_oracle
    (fun g hg => by rw [Set.mem_singleton_iff.mp hg]; exact .const' s)

end RecursiveIn

@[simp]
lemma recursiveIn_empty_iff :
    RecursiveIn {} f ↔ Partrec f :=
  ⟨fun hf => hf.partrec_of_oracle (Set.forall_mem_empty.mpr ⟨⟩), fun hf => hf.recursiveIn⟩

/-- A partial function `f` is partial recursive if and only if it is recursive in
every partial function `g`. -/
theorem partrec_iff_forall_recursiveIn_singleton :
    Partrec f ↔ ∀ g, RecursiveIn {g} f :=
  ⟨fun hf _ => hf.recursiveIn, fun hf => (hf (fun _ => .none)).partrec_of_const⟩

namespace ComputableIn

protected theorem const (s : σ) : ComputableIn O (fun _ : α => s) :=
  (Primrec.const s).computableIn

protected theorem id : ComputableIn O (@id α) :=
  Primrec.id.computableIn

protected theorem fst : ComputableIn O (@Prod.fst α β) :=
  Primrec.fst.computableIn

protected theorem snd : ComputableIn O (@Prod.snd α β) :=
  Primrec.snd.computableIn

protected theorem unpair : ComputableIn O Nat.unpair :=
  Primrec.unpair.computableIn

protected theorem succ : ComputableIn O Nat.succ :=
  Primrec.succ.computableIn

protected theorem sumInl : ComputableIn O (@Sum.inl α β) :=
  Primrec.sumInl.computableIn

protected theorem sumInr : ComputableIn O (@Sum.inr α β) :=
  Primrec.sumInr.computableIn

end ComputableIn

end
universe u v w t r a
/-
Copyright (c) 2022 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/


/-!
# Rank in a well-founded relation

For `r` a well-founded relation, `WellFounded.rank r a` is recursively defined as the least
ordinal greater than the ranks of all elements below `a`.
-/



variable {α : Type u} {a b : α}

/-! ### Rank of an accessible value -/

namespace Acc

variable {r : α → α → Prop}

/-- The rank of an element `a` accessible under a relation `r` is defined recursively as the
smallest ordinal greater than the ranks of all elements below it (i.e. elements `b` such that
`r b a`). -/
noncomputable def rank (h : Acc r a) : Ordinal.{u} :=
  Acc.recOn h fun a _h ih => ⨆ b : { b // r b a }, Order.succ (ih b b.2)

theorem rank_eq (h : Acc r a) :
    h.rank = ⨆ b : { b // r b a }, Order.succ (h.inv b.2).rank := by
  change (Acc.intro a fun _ => h.inv).rank = _
  rfl

/-- if `r a b` then the rank of `a` is less than the rank of `b`. -/
theorem rank_lt_of_rel (hb : Acc r b) (h : r a b) : (hb.inv h).rank < hb.rank :=
  (Order.lt_succ _).trans_le <| by
    rw [hb.rank_eq]
    exact Ordinal.le_iSup _ (⟨a, h⟩ : {a // r a b})

theorem mem_range_rank_of_le {o : Ordinal} (ha : Acc r a) (ho : o ≤ ha.rank) :
    ∃ (b : α) (hb : Acc r b), hb.rank = o := by
  obtain rfl | ho := ho.eq_or_lt
  · exact ⟨a, ha, rfl⟩
  · revert ho
    refine ha.recOn fun a ha IH ho ↦ ?_
    rw [rank_eq, Ordinal.lt_iSup_iff] at ho
    obtain ⟨⟨b, hb⟩, ho⟩ := ho
    rw [Order.lt_succ_iff] at ho
    obtain rfl | ho := ho.eq_or_lt
    exacts [⟨b, ha b hb, rfl⟩, IH _ hb ho]

end Acc

/-! ### Rank in a well-founded relation -/

namespace WellFounded

variable (r : α → α → Prop) [hwf : WellFounded r]

/-- The rank of an element `a` under a well-founded relation `r` is defined recursively as the
smallest ordinal greater than the ranks of all elements below it (i.e. elements `b` such that
`r b a`). -/
noncomputable def rank (a : α) : Ordinal.{u} :=
  (hwf.apply a).rank

theorem rank_eq (a : α) : rank r a = ⨆ b : { b // r b a }, Order.succ (rank r b) :=
  (hwf.apply a).rank_eq

variable {r : α → α → Prop} [hwf : WellFounded r]

theorem rank_lt_of_rel (h : r a b) : rank r a < rank r b :=
  Acc.rank_lt_of_rel _ h

theorem mem_range_rank_of_le {o : Ordinal} (h : o ≤ rank r a) : o ∈ Set.range (rank r) := by
  obtain ⟨b, hb, rfl⟩ := Acc.mem_range_rank_of_le (hwf.apply a) h
  exact ⟨b, rfl⟩

end WellFounded

theorem WellFoundedLT.rank_strictMono [Preorder α] [WellFoundedLT α] :
    StrictMono (WellFounded.rank (α := α) (· < ·)) :=
  fun _ _ => WellFounded.rank_lt_of_rel

theorem WellFoundedGT.rank_strictAnti [Preorder α] [WellFoundedGT α] :
    StrictAnti (WellFounded.rank (α := α) (· > ·)) :=
  fun _ _ a => WellFounded.rank_lt_of_rel a

@[simp]
theorem WellFounded.rank_eq_typein (r) [IsWellOrder α r] : rank r = Ordinal.typein r := by
  classical
  let := linearOrderOfSTO r
  ext a
  exact InitialSeg.eq (⟨(OrderEmbedding.ofStrictMono _ WellFoundedLT.rank_strictMono).ltEmbedding,
    fun a b h ↦ mem_range_rank_of_le h.le⟩) (Ordinal.typein r) a

-- exact source: IUCompactConflictTreeFieldStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology Classical
open JPCube (Cantor)
abbrev Baire := ℕ → ℕ
abbrev TreeCode := List ℕ → Bool
abbrev Source := Baire × Cantor

def PrefixClosed (T : TreeCode) : Prop :=
  ∀ p q : List ℕ, T (p ++ q) = true → T p = true

def prefixOf (a : Baire) (n : ℕ) : List ℕ :=
  List.ofFn fun i : Fin n => a i

def OnBranch (T : TreeCode) (a : Baire) : Prop :=
  ∀ n, T (prefixOf a n) = true

def NoBranch (T : TreeCode) : Prop := ¬ ∃ a, OnBranch T a

def row (x : Source) (n : ℕ) : Source :=
  (x.1,fun i => x.2 (i+n))

def stage (n : ℕ) : Setoid Source := Setoid.ker (fun x : Source => row x n)

def fixedRelation : Setoid Source where
  r x y := x.1 = y.1 ∧ TauCeti.eZero x.2 y.2
  iseqv := ⟨
    fun _ => ⟨rfl,Filter.EventuallyEq.rfl⟩,
    fun h => ⟨h.1.symm,h.2.symm⟩,
    fun h k => ⟨h.1.trans k.1,h.2.trans k.2⟩⟩

theorem row_measurable (n : ℕ) : Measurable (fun x : Source => row x n) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply (i+n)).comp measurable_snd)

theorem fixedRelation_hyperfinite : DJK.Hyperfinite fixedRelation := by
  classical
  refine ⟨stage,fun m n hm => Setoid.le_def.mpr (fun {x y} h => ?_),
    fun n => measurableSet_eq_fun ((row_measurable n).comp measurable_fst)
      ((row_measurable n).comp measurable_snd),?_,?_⟩
  · change row x m = row y m at h
    change row x n = row y n
    have hh := congrArg Prod.fst h
    change x.1 = y.1 at hh
    refine Prod.ext hh (funext fun i => ?_)
    have e := congrFun (congrArg Prod.snd h) (i+(n-m))
    simpa only [row,Nat.add_assoc,Nat.sub_add_cancel hm] using e
  · intro n x
    let code (y : {y | stage n x y}) (i : Fin n) := y.val.2 i
    have hc : Injective code := by
      intro a b h
      have eA : row x n = row a.val n := a.property
      have eB : row x n = row b.val n := b.property
      have e := eA.symm.trans eB
      apply Subtype.ext
      have hh := congrArg Prod.fst e
      change a.val.1 = b.val.1 at hh
      apply Prod.ext hh
      funext k
      by_cases hlt : k < n
      · exact congrFun h ⟨k,hlt⟩
      · have hh := congrFun (congrArg Prod.snd e) (k-n)
        simpa only [row,Nat.sub_add_cancel (le_of_not_gt hlt)] using hh
    let : Finite {y | stage n x y} := Finite.of_injective code hc
    exact Set.toFinite _
  · intro x y
    change x.1 = y.1 ∧ TauCeti.eZero x.2 y.2 ↔ ∃ n, row x n = row y n
    rw [TauCeti.eZero_iff,eventually_atTop]
    constructor
    · rintro ⟨h,⟨n,hn⟩⟩
      exact ⟨n,Prod.ext h (funext fun i => hn (i+n) (Nat.le_add_left n i))⟩
    · rintro ⟨n,hn⟩
      have hxy := congrArg Prod.fst hn
      change x.1 = y.1 at hxy
      refine ⟨hxy,n,fun i hi => ?_⟩
      have hh := congrFun (congrArg Prod.snd hn) (i-n)
      simpa only [row,Nat.sub_add_cancel hi] using hh

theorem prefix_value_measurable (n : ℕ) (T : TreeCode) :
    Measurable (fun a : Baire => T (prefixOf a n)) :=
  (measurable_of_countable (fun u : Fin n → ℕ => T (List.ofFn u))).comp
    (measurable_pi_iff.mpr fun i => measurable_pi_apply i.val)

theorem onBranch_borel (T : TreeCode) : MeasurableSet {a : Baire | OnBranch T a} := by
  rw [show {a : Baire | OnBranch T a} = ⋂ n, {a | T (prefixOf a n) = true} by
    ext a; simp [OnBranch]]
  exact MeasurableSet.iInter fun n => prefix_value_measurable n T (measurableSet_singleton true)

def branchField (T : TreeCode) (x : Source) : Set Cantor :=
  if OnBranch T x.1 then {z | TauCeti.eZero x.2 z} else {fun _ => false}

theorem branchField_invariant (T : TreeCode) (x y : Source) (h : fixedRelation x y) :
    branchField T x = branchField T y := by
  rw [branchField,branchField,h.1]
  split
  · ext z
    exact ⟨fun hz => h.2.symm.trans hz,fun hz => h.2.trans hz⟩
  · rfl

theorem branchField_nonempty_countable (T : TreeCode) (x : Source) :
    (branchField T x).Nonempty ∧ (branchField T x).Countable := by
  classical
  by_cases h : OnBranch T x.1
  · rw [branchField,ite_eq_left h]
    refine ⟨⟨x.2,Filter.EventuallyEq.rfl⟩,?_⟩
    have he : {z : Cantor | TauCeti.eZero x.2 z}
        = ⋃ S : Finset ℕ, {JPCube.flip S x.2} := by
      ext z
      constructor
      · intro hz
        have hz' : CubeTrace.E0 x.2 z := by
          rw [CubeTrace.e0_iff_eventual,← eventually_atTop]
          exact TauCeti.eZero_iff.mp hz
        refine mem_iUnion.mpr ⟨hz'.toFinset,?_⟩
        rw [Set.mem_singleton_iff]
        funext i
        have hmem := hz'.mem_toFinset (a := i)
        by_cases hx : x.2 i = z i
        · simp [JPCube.flip,hmem,hx]
        · rw [JPCube.flip,ite_eq_left (hmem.mpr hx)]
          cases hx' : x.2 i <;> cases hz' : z i <;> simp_all
      · rintro hz
        obtain ⟨S,hs⟩ := mem_iUnion.mp hz
        have hs' := AnchorLookup.e0_flip S x.2
        rw [Set.mem_singleton_iff.mp hs]
        exact TauCeti.eZero_iff.mpr (eventually_atTop.mpr ((CubeTrace.e0_iff_eventual _ _).mp hs'))
    rw [he]
    exact Set.countable_iUnion fun _ => countable_singleton _
  · rw [branchField,ite_eq_right h]
    exact ⟨singleton_nonempty _,countable_singleton _⟩

theorem branchField_borel (T : TreeCode) :
    MeasurableSet {p : Source × Cantor | p.2 ∈ branchField T p.1} := by
  have hB : MeasurableSet {p : Source × Cantor | OnBranch T p.1.1} :=
    (measurable_fst.comp measurable_fst) (onBranch_borel T)
  have h0 : MeasurableSet {p : Source × Cantor | TauCeti.eZero p.1.2 p.2} := by
    rw [show {p : Source × Cantor | TauCeti.eZero p.1.2 p.2} =
      ⋃ n : ℕ, ⋂ i ≥ n, {p | p.1.2 i = p.2 i} by
        ext p; simp [TauCeti.eZero_iff,eventually_atTop]]
    exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun (_ : n ≤ i) => measurableSet_eq_fun
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
        ((measurable_pi_apply i).comp measurable_snd)
  have hZ : MeasurableSet {p : Source × Cantor | p.2 = fun _ => false} :=
    measurableSet_eq_fun measurable_snd measurable_const
  have e : {p : Source × Cantor | p.2 ∈ branchField T p.1}
      = ({p | OnBranch T p.1.1} ∩ {p | TauCeti.eZero p.1.2 p.2}) ∪
        ({p | OnBranch T p.1.1}ᶜ ∩ {p | p.2 = fun _ => false}) := by
    ext p
    by_cases h : OnBranch T p.1.1 <;> simp [branchField,h]
  rw [e]
  exact (hB.inter h0).union (hB.compl.inter hZ)

theorem strictChoice_branchField_iff (T : TreeCode) :
    (∃ g : Source → Cantor, Measurable g ∧ (∀ x y, fixedRelation x y → g x = g y) ∧
      ∀ x, g x ∈ branchField T x) ↔ NoBranch T := by
  constructor
  · rintro ⟨g,hgm,hgi,hg⟩ ⟨a,ha⟩
    let s (x : (univ : Set Cantor)) := g (a,x.val)
    have hm : Measurable s := hgm.comp (measurable_const.prodMk measurable_subtype_coe)
    refine AnchorLookup.e0_nonsmooth_on_residual MeasurableSet.univ Filter.univ_mem s hm ?_
    have hval (x : Cantor) : TauCeti.eZero x (g (a,x)) := by simpa [branchField,ha] using hg (a,x)
    intro x y
    constructor
    · intro e
      have he : g (a,x.val) = g (a,y.val) := e
      rw [CubeTrace.e0_iff_eventual,← eventually_atTop]
      exact TauCeti.eZero_iff.mp ((he ▸ hval x.val).trans (hval y.val).symm)
    · intro h
      exact hgi _ _ ⟨rfl,TauCeti.eZero_iff.mpr (eventually_atTop.mpr ((CubeTrace.e0_iff_eventual _ _).mp h))⟩
  · intro h
    refine ⟨fun _ _ => false,measurable_const,fun _ _ _ => rfl,?_⟩
    intro x
    have hx : ¬ OnBranch T x.1 := fun hB => h ⟨_,hB⟩
    simp [branchField,hx]

#print axioms fixedRelation_hyperfinite
#print axioms branchField_borel
#print axioms strictChoice_branchField_iff
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictTreeHardnessStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Filter Function MeasureTheory
open scoped Topology Classical

def realizes (w : List ℕ) (x : Baire) : Prop :=
  ∀ i < w.length, x i = w[i]?.getD 0

theorem realizes_prefix (x y : Baire) (n : ℕ) :
    realizes (prefixOf x n) y ↔ ∀ i < n, y i = x i := by
  have hn : (prefixOf x n).length = n := by simp [prefixOf]
  constructor
  · intro h i hi
    have hh := h i (hn.symm ▸ hi)
    rw [List.getElem?_eq_getElem (hn.symm ▸ hi),Option.getD_some] at hh
    simpa only [prefixOf,List.getElem_ofFn] using hh
  · intro h i hi
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    simpa only [prefixOf,List.getElem_ofFn] using h i (hn ▸ hi)

noncomputable def imageTree (f : Baire → Baire) (a : Baire) (w : List ℕ) : Bool :=
  decide (∃ z : Baire, realizes w z ∧ ∀ i < w.length, f z i = a i)

theorem imageTree_prefixClosed (f : Baire → Baire) (a : Baire) : PrefixClosed (imageTree f a) := by
  intro p q h
  obtain ⟨z,hz,hfa⟩ := of_decide_eq_true h
  have hlen (i : ℕ) (hi : i < p.length) : i < (p ++ q).length := by
    simp only [List.length_append]
    omega
  apply decide_eq_true
  refine ⟨z,fun i hi => ?_,fun i hi => hfa i (hlen i hi)⟩
  have hh := hz i (hlen i hi)
  rwa [List.getElem?_append_left hi] at hh

theorem imageTree_continuous (f : Baire → Baire) : Continuous (imageTree f) := by
  apply continuous_pi
  intro w
  let tag (v : Fin w.length → ℕ) : Bool :=
    decide (∃ z : Baire, realizes w z ∧ ∀ i : Fin w.length, f z i = v i)
  have hm : Continuous (fun a : Baire => tag (fun i : Fin w.length => a i)) :=
    (continuous_of_discreteTopology (f := tag)).comp (continuous_pi fun i =>
      continuous_apply i.val)
  convert hm using 1
  funext a
  simp only [imageTree,tag,Fin.forall_iff]

theorem imageTree_branch_iff (f : Baire → Baire) (hf : Continuous f) (a : Baire) :
    (∃ b, OnBranch (imageTree f a) b) ↔ a ∈ range f := by
  constructor
  · rintro ⟨b,hb⟩
    have hw (n : ℕ) : ∃ z : Baire, (∀ i < n, z i = b i) ∧ (∀ i < n, f z i = a i) := by
      obtain ⟨z,hz,hfa⟩ := of_decide_eq_true (hb n)
      refine ⟨z,(realizes_prefix b z n).mp hz,?_⟩
      simpa only [prefixOf,List.length_ofFn] using hfa
    choose z hz hfz using hw
    have hT (c : Baire) (v : ℕ → Baire) (hv : ∀ n i, i < n → v n i = c i) :
        Tendsto v atTop (𝓝 c) := by
      apply tendsto_pi_nhds.mpr
      intro i
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop (i+1)).mono fun n hn => ?_)
      exact (hv n i (lt_of_lt_of_le (Nat.lt_succ_self _) hn)).symm
    exact ⟨b, tendsto_nhds_unique (hf.continuousAt.tendsto.comp (hT b z hz))
      (hT a (f ∘ z) hfz)⟩
  · rintro ⟨b,rfl⟩
    refine ⟨b,fun n => decide_eq_true ⟨b,?_ ,fun _ _ => rfl⟩⟩
    exact (realizes_prefix b b n).mpr fun _ _ => rfl

/-- The ordinary coanalytic hardness home: actual prefix-closed trees,
not arbitrary relations on coded finite nodes. -/
theorem noBranch_continuous_reduction {A : Set Baire} (hA : AnalyticSet Aᶜ) :
    ∃ t : Baire → {T : TreeCode // PrefixClosed T}, Continuous t ∧
      ∀ a, a ∈ A ↔ NoBranch (t a).val := by
  rw [AnalyticSet] at hA
  rcases hA with h | ⟨f,hf,hr⟩
  · refine ⟨fun _ => ⟨fun _ => false,fun _ _ e => e⟩,continuous_const,?_⟩
    intro a
    constructor
    · intro _ hh
      obtain ⟨_,hb⟩ := hh
      exact Bool.false_ne_true (hb 0)
    · intro _
      by_contra hn
      have ha : a ∈ Aᶜ := hn
      rw [h] at ha
      exact ha
  · refine ⟨fun a => ⟨imageTree f a,imageTree_prefixClosed f a⟩,
      (imageTree_continuous f).subtype_mk _,fun a => ?_⟩
    have he := (imageTree_branch_iff f hf a).trans (show a ∈ range f ↔ a ∈ Aᶜ by rw [hr])
    simpa only [NoBranch,not_not,mem_compl_iff] using he.symm.not

#print axioms noBranch_continuous_reduction
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictRawSyntaxStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function
open JPCube (Cantor)
open scoped Topology Classical


abbrev Syntax (A : Type u) := List ℕ → A ⊕ Bool

def cut {A : Type u} (code : Syntax A) (i : ℕ) : Syntax A := fun w => code (i :: w)
def leaf {A : Type u} (a : A) : Syntax A := fun _ => Sum.inl a

def negate {A : Type u} (code : Syntax A) : Syntax A
  | [] => Sum.inr false
  | _ :: w => code w

def join {A : Type u} (codes : ℕ → Syntax A) : Syntax A
  | [] => Sum.inr true
  | i :: w => codes i w

def either {A : Type u} (a b : Syntax A) : Syntax A :=
  join (fun i => if i = 0 then a else b)

def both {A : Type u} (a b : Syntax A) : Syntax A := negate (either (negate a) (negate b))

def eval {A : Type u} {Y : Type v} (basic : A → Set Y) : ℕ → Syntax A → Set Y
  | 0, e => match e [] with
    | Sum.inl a => basic a
    | Sum.inr _ => ∅
  | d+1, e => match e [] with
    | Sum.inl a => basic a
    | Sum.inr false => (eval basic d (cut e 0))ᶜ
    | Sum.inr true => ⋃ i, eval basic d (cut e i)

def bounded {A : Type u} : ℕ → Syntax A → Prop
  | 0, e => ∃ a, e [] = Sum.inl a
  | d+1, e => match e [] with
    | Sum.inl _ => True
    | Sum.inr false => bounded d (cut e 0)
    | Sum.inr true => ∀ i, bounded d (cut e i)

@[simp] theorem eval_leaf {A : Type u} {Y : Type v} (g : A → Set Y) (d : ℕ) (a : A) :
    eval g d (leaf a) = g a := by cases d <;> rfl

@[simp] theorem eval_negate {A : Type u} {Y : Type v} (g : A → Set Y) (d : ℕ) (a : Syntax A) :
    eval g (d+1) (negate a) = (eval g d a)ᶜ := rfl

@[simp] theorem eval_join {A : Type u} {Y : Type v} (g : A → Set Y) (d : ℕ) (a : ℕ → Syntax A) :
    eval g (d+1) (join a) = ⋃ i, eval g d (a i) := rfl

@[simp] theorem eval_either {A : Type u} {Y : Type v} (g : A → Set Y)
    (d : ℕ) (a b : Syntax A) :
    eval g (d+1) (either a b) = eval g d a ∪ eval g d b := by
  rw [either,eval_join]
  ext y
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    by_cases h : i = 0
    · exact Or.inl (by simpa [h] using hi)
    · exact Or.inr (by simpa [h] using hi)
  · rintro (ha | hb)
    · exact mem_iUnion.mpr ⟨0,by simpa using ha⟩
    · exact mem_iUnion.mpr ⟨1,by simpa using hb⟩

@[simp] theorem eval_both {A : Type u} {Y : Type v} (g : A → Set Y)
    (d : ℕ) (a b : Syntax A) :
    eval g (d+3) (both a b) = eval g d a ∩ eval g d b := by
  simp only [both,eval_negate,eval_either,compl_union,compl_compl]

@[simp] theorem bounded_leaf {A : Type u} (d : ℕ) (a : A) :
    bounded d (leaf a) := by cases d with
  | zero => exact ⟨a,rfl⟩
  | succ _ => trivial

@[simp] theorem bounded_negate {A : Type u} {d : ℕ} {a : Syntax A} (h : bounded d a) :
    bounded (d+1) (negate a) := h

@[simp] theorem bounded_join {A : Type u} {d : ℕ} {a : ℕ → Syntax A}
    (h : ∀ i, bounded d (a i)) : bounded (d+1) (join a) := h

theorem bounded_either {A : Type u} {d : ℕ} {a b : Syntax A}
    (ha : bounded d a) (hb : bounded d b) : bounded (d+1) (either a b) := by
  apply bounded_join
  intro i
  by_cases h : i = 0
  · simpa [h] using ha
  · simpa [h] using hb

theorem bounded_both {A : Type u} {d : ℕ} {a b : Syntax A}
    (ha : bounded d a) (hb : bounded d b) : bounded (d+3) (both a b) :=
  bounded_negate (bounded_either (bounded_negate ha) (bounded_negate hb))

section
variable {A : Type u} {P : Type w} [TopologicalSpace A] [TopologicalSpace P]

theorem continuous_leaf {a : P → A} (h : Continuous a) :
    Continuous (fun p => leaf (a p)) :=
  continuous_pi fun _ => continuous_inl.comp h

theorem continuous_negate {a : P → Syntax A} (h : Continuous a) :
    Continuous (fun p => negate (a p)) := by
  apply continuous_pi
  rintro (_ | ⟨i,w⟩)
  · exact continuous_const
  · exact (continuous_apply w).comp h

theorem continuous_join {a : ℕ → P → Syntax A} (h : ∀ i, Continuous (a i)) :
    Continuous (fun p => join (fun i => a i p)) := by
  apply continuous_pi
  rintro (_ | ⟨i,w⟩)
  · exact continuous_const
  · exact (continuous_apply w).comp (h i)

theorem continuous_either {a b : P → Syntax A} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun p => either (a p) (b p)) := by
  apply continuous_join
  intro i
  by_cases h : i = 0
  · simpa [h] using ha
  · simpa [h] using hb

theorem continuous_both {a b : P → Syntax A} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun p => both (a p) (b p)) :=
  continuous_negate (continuous_either (continuous_negate ha) (continuous_negate hb))
end

inductive Atom where
  | empty
  | pre (w : List ℕ)
  | bitEq (i : ℕ)
  | bitZero (i : ℕ)

instance : TopologicalSpace Atom := ⊥
instance : DiscreteTopology Atom := ⟨rfl⟩

def basic : Atom → Set (Source × Cantor)
  | .empty => ∅
  | .pre w => {p | realizes w p.1.1}
  | .bitEq i => {p | p.1.2 i = p.2 i}
  | .bitZero i => {p | p.2 i = false}

def wordAt (j : ℕ) : List ℕ := (Encodable.decode j).getD []

theorem wordAt_surjective : Surjective wordAt := by
  intro w
  exact ⟨Encodable.encode w,by simp [wordAt]⟩

noncomputable def stemLayer (T : TreeCode) (n : ℕ) : Syntax Atom :=
  join fun i => leaf (if (wordAt i).length = n ∧ T (wordAt i) = true then
    Atom.pre (wordAt i) else Atom.empty)

noncomputable def branchSyntax (T : TreeCode) : Syntax Atom :=
  negate (join fun n => negate (stemLayer T n))

def e0Syntax : Syntax Atom :=
  join fun n => negate (join fun i =>
    if n ≤ i then negate (leaf (Atom.bitEq i)) else leaf Atom.empty)

def zeroSyntax : Syntax Atom :=
  negate (join fun i => negate (leaf (Atom.bitZero i)))

/-- A raw union/complement/clopen syntax tree, not just a jointly Borel family. -/
noncomputable def compileField (T : TreeCode) : Syntax Atom :=
  either (both (branchSyntax T) e0Syntax) (both (negate (branchSyntax T)) zeroSyntax)

theorem compileField_continuous : Continuous compileField := by
  have h (n : ℕ) : Continuous (fun T => stemLayer T n) := by
    apply continuous_join
    intro i
    apply continuous_leaf
    exact (continuous_of_discreteTopology (f := fun b : Bool =>
      if (wordAt i).length = n ∧ b = true then Atom.pre (wordAt i) else Atom.empty)).comp
        (continuous_apply (wordAt i))
  have hB : Continuous branchSyntax := continuous_negate
    (continuous_join fun n => continuous_negate (h n))
  exact continuous_either (continuous_both hB continuous_const)
    (continuous_both (continuous_negate hB) continuous_const)

theorem stemLayer_bounded (T : TreeCode) (n d : ℕ) : bounded (d+1) (stemLayer T n) :=
  bounded_join fun _ => bounded_leaf _ _

theorem branchSyntax_bounded (T : TreeCode) (d : ℕ) : bounded (d+4) (branchSyntax T) :=
  bounded_negate (bounded_join fun n => bounded_negate (stemLayer_bounded T n d))

theorem e0Syntax_bounded (d : ℕ) : bounded (d+4) e0Syntax := by
  refine bounded_join fun n => bounded_negate (bounded_join fun i => ?_)
  by_cases h : n ≤ i
  · rw [ite_eq_left h]
    exact bounded_negate (bounded_leaf _ _)
  · rw [ite_eq_right h]
    exact bounded_leaf _ _

theorem zeroSyntax_bounded (d : ℕ) : bounded (d+3) zeroSyntax :=
  bounded_negate (bounded_join fun _ => bounded_negate (bounded_leaf _ _))

theorem compileField_bounded (T : TreeCode) : bounded 9 (compileField T) :=
  bounded_either (bounded_both (branchSyntax_bounded T 1) (e0Syntax_bounded 1))
    (bounded_both (bounded_negate (branchSyntax_bounded T 0)) (zeroSyntax_bounded 2))

end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictRawTruthStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function
open scoped Classical


abbrev permitted {A : Type u} (c : Syntax A) (w : List ℕ) (i : ℕ) : Prop :=
  c w = Sum.inr true ∨ c w = Sum.inr false ∧ i = 0

abbrev treeStep {A : Type u} (c : Syntax A) (v w : List ℕ) : Prop :=
  ∃ i, v = w ++ [i] ∧ permitted c w i

def reachLevel {A : Type u} (c : Syntax A) : ℕ → List ℕ → Prop
  | 0,w => w = []
  | n+1,w => ∃ p, reachLevel c n p ∧ treeStep c w p

def reachable {A : Type u} (c : Syntax A) (w : List ℕ) : Prop :=
  ∃ n, reachLevel c n w

def rawValid {A : Type u} (c : Syntax A) : Prop :=
  Acc (treeStep c) []

theorem reachable_root {A : Type u} (c : Syntax A) : reachable c [] := ⟨0,rfl⟩

theorem reachable_step {A : Type u} {c : Syntax A} {v w : List ℕ}
    (hw : reachable c w) (h : treeStep c v w) : reachable c v := by
  obtain ⟨n,hn⟩ := hw
  exact ⟨n+1,w,hn,h⟩

theorem acc_of_reachable {A : Type u} {c : Syntax A} (hV : rawValid c)
    {w : List ℕ} (hw : reachable c w) : Acc (treeStep c) w := by
  obtain ⟨n,hn⟩ := hw
  induction n generalizing w with
  | zero =>
    change w = [] at hn
    subst w
    exact hV
  | succ n ih =>
    obtain ⟨p,hp,hstep⟩ := hn
    exact (ih hp).inv hstep

/-- Ordinary unbounded decoding uses accessibility only at an actually
reached node; irrelevant data below terminal or non-live children is ignored. -/
noncomputable def decodeAt {A : Type u} {Y : Type v} (base : A → Set Y) (c : Syntax A)
    (w : List ℕ) (h : Acc (treeStep c) w) : Set Y :=
  h.recOn (motive := fun _ _ => Set Y) fun p _ rec =>
    if hnot : c p = Sum.inr false then
      (rec (p ++ [0]) ⟨0,rfl,Or.inr ⟨hnot,rfl⟩⟩)ᶜ
    else if hall : c p = Sum.inr true then
      ⋃ i, rec (p ++ [i]) ⟨i,rfl,Or.inl hall⟩
    else ⋃ a, if c p = Sum.inl a then base a else ∅

theorem decodeAt_leaf {A : Type u} {Y : Type v} (base : A → Set Y) {c : Syntax A}
    {w : List ℕ} (h : Acc (treeStep c) w) {a : A} (hc : c w = Sum.inl a) :
    decodeAt base c w h = base a := by
  cases h
  simp only [decodeAt,hc,Sum.inl_ne_inr,dite_false,Sum.inl.injEq]
  ext y
  simp

theorem decodeAt_negate {A : Type u} {Y : Type v} (base : A → Set Y) {c : Syntax A}
    {w : List ℕ} (h : Acc (treeStep c) w) (hc : c w = Sum.inr false) :
    decodeAt base c w h =
      (decodeAt base c (w++[0]) (h.inv ⟨0,rfl,Or.inr ⟨hc,rfl⟩⟩))ᶜ := by
  cases h
  simp only [decodeAt,dite_eq_left hc]

theorem decodeAt_join {A : Type u} {Y : Type v} (base : A → Set Y) {c : Syntax A}
    {w : List ℕ} (h : Acc (treeStep c) w) (hc : c w = Sum.inr true) :
    decodeAt base c w h =
      ⋃ i, decodeAt base c (w++[i]) (h.inv ⟨i,rfl,Or.inl hc⟩) := by
  have hn : c w ≠ Sum.inr false := by simp [hc]
  cases h
  simp only [decodeAt,dite_eq_right hn,dite_eq_left hc]

def TruthRecord {A : Type u} {Y : Type v} (base : A → Set Y) (c : Syntax A)
    (y : Y) (b : List ℕ → Bool) : Prop :=
  ∀ w, reachable c w →
    (∀ a, c w = Sum.inl a → (b w = true ↔ y ∈ base a)) ∧
    (c w = Sum.inr false → (b w = true ↔ b (w++[0]) ≠ true)) ∧
    (c w = Sum.inr true → (b w = true ↔ ∃ i, b (w++[i]) = true))

theorem exists_truthRecord {A : Type u} {Y : Type v} (base : A → Set Y) (c : Syntax A)
    (h : rawValid c) (y : Y) : ∃ b, TruthRecord base c y b := by
  classical
  let b (w : List ℕ) : Bool := if hw : reachable c w then
    decide (y ∈ decodeAt base c w (acc_of_reachable h hw)) else false
  have hb {w : List ℕ} (hw : reachable c w) :
      b w = true ↔ y ∈ decodeAt base c w (acc_of_reachable h hw) := by
    simp [b,hw]
  refine ⟨b,fun w hw => ⟨?_,?_,?_⟩⟩
  · intro a he
    rw [hb hw,decodeAt_leaf _ _ he]
  · intro he
    have hstep : treeStep c (w++[0]) w := ⟨0,rfl,Or.inr ⟨he,rfl⟩⟩
    rw [hb hw,decodeAt_negate _ _ he]
    exact (not_congr (hb (reachable_step hw hstep))).symm
  · intro he
    rw [hb hw,decodeAt_join _ _ he,mem_iUnion]
    exact exists_congr fun i => (hb (reachable_step hw ⟨i,rfl,Or.inl he⟩)).symm

theorem truthRecord_correct {A : Type u} {Y : Type v} {base : A → Set Y} {c : Syntax A}
    {y : Y} {b : List ℕ → Bool} (hb : TruthRecord base c y b)
    {w : List ℕ} (hw : reachable c w) (h : Acc (treeStep c) w) :
    b w = true ↔ y ∈ decodeAt base c w h := by
  induction h with
  | intro w h ih =>
    rcases hc : c w with a | _ | _
    · rw [decodeAt_leaf _ _ hc]
      exact (hb w hw).1 _ hc
    · have hstep : treeStep c (w++[0]) w := ⟨0,rfl,Or.inr ⟨hc,rfl⟩⟩
      rw [decodeAt_negate _ _ hc,(hb w hw).2.1 hc]
      exact not_congr (ih _ hstep (reachable_step hw hstep))
    · rw [decodeAt_join _ _ hc,(hb w hw).2.2 hc,mem_iUnion]
      exact exists_congr fun i =>
        ih _ ⟨i,rfl,Or.inl hc⟩ (reachable_step hw ⟨i,rfl,Or.inl hc⟩)

theorem rawValid_iff_no_chain {A : Type u} (c : Syntax A) :
    rawValid c ↔ ¬ ∃ z : ℕ → List ℕ, z 0 = [] ∧
      ∀ n, treeStep c (z (n+1)) (z n) := by
  classical
  change Acc (treeStep c) [] ↔ _
  exact ⟨fun h hs => (not_acc_iff_exists_descending_chain.mpr hs) h,
    fun h => by_contra fun hn => h (not_acc_iff_exists_descending_chain.mp hn)⟩

#print axioms exists_truthRecord
#print axioms truthRecord_correct
#print axioms rawValid_iff_no_chain
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictRawMeasurableStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory MeasurableSpace
open JPCube (Cantor)
open scoped Topology Classical


section
variable {R : Type w} [MeasurableSpace R]

theorem measurable_implication {p q : R → Prop} (hp : MeasurableSet {r | p r})
    (hq : MeasurableSet {r | q r}) : MeasurableSet {r | p r → q r} := by
  have h : {r | p r → q r} = {r | p r}ᶜ ∪ {r | q r} := by
    ext r
    simp [imp_iff_not_or]
  rw [h]
  exact hp.compl.union hq

theorem measurable_equivalence {p q : R → Prop} (hp : MeasurableSet {r | p r})
    (hq : MeasurableSet {r | q r}) : MeasurableSet {r | p r ↔ q r} := by
  have h : {r | p r ↔ q r} = {r | p r → q r} ∩ {r | q r → p r} := by
    ext r
    simp [iff_iff_implies_and_implies]
  rw [h]
  exact (measurable_implication hp hq).inter (measurable_implication hq hp)

end

abbrev NatSyntax := ℕ → ℕ

def interpretTags {A : Type u} (d : ℕ → A ⊕ Bool) (c : NatSyntax) : Syntax A :=
  fun w => d (c (Encodable.encode w))

section
variable {A : Type u} (d : ℕ → A ⊕ Bool)

theorem tag_test_measurable (w : List ℕ) (a : A ⊕ Bool) :
    MeasurableSet {c : NatSyntax | interpretTags d c w = a} :=
  (measurable_pi_apply (Encodable.encode w) : Measurable (fun c : NatSyntax => c (Encodable.encode w)))
     ((Set.to_countable {i : ℕ | d i = a}).measurableSet)

theorem permitted_measurable (w : List ℕ) (i : ℕ) : MeasurableSet {c : NatSyntax | permitted (interpretTags d c) w i} := by
  by_cases hi : i = 0
  · have h : {c : NatSyntax | permitted (interpretTags d c) w i} = {c | interpretTags d c w = Sum.inr true} ∪
      {c | interpretTags d c w = Sum.inr false} := by ext c; simp [permitted,hi]
    rw [h]
    exact (tag_test_measurable d w _).union
      (tag_test_measurable d w _)
  · have h : {c : NatSyntax | permitted (interpretTags d c) w i} = {c | interpretTags d c w = Sum.inr true} := by
      ext c; simp [permitted,hi]
    rw [h]
    exact tag_test_measurable d w _

theorem fixedStep_measurable (v w : List ℕ) : MeasurableSet {c : NatSyntax | treeStep (interpretTags d c) v w} := by
  have h : {c : NatSyntax | treeStep (interpretTags d c) v w} = ⋃ i : ℕ, ⋃ _ : v = w ++ [i], {c | permitted (interpretTags d c) w i} := by
    ext c
    simp [treeStep]
  rw [h]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => permitted_measurable d w i

theorem reachLevel_measurable (n : ℕ) (w : List ℕ) :
    MeasurableSet {c : NatSyntax | reachLevel (interpretTags d c) n w} := by
  induction n generalizing w with
  | zero =>
    change MeasurableSet {c : NatSyntax | w = []}
    exact MeasurableSet.const _
  | succ n ih =>
    have h : {c : NatSyntax | reachLevel (interpretTags d c) (n+1) w} =
        ⋃ p : List ℕ, {c | reachLevel (interpretTags d c) n p} ∩ {c | treeStep (interpretTags d c) w p} := by
      ext c
      simp [reachLevel]
    rw [h]
    exact MeasurableSet.iUnion fun p => (ih p).inter (fixedStep_measurable d _ _)

theorem reachable_measurable (w : List ℕ) : MeasurableSet {c : NatSyntax | reachable (interpretTags d c) w} := by
  have h : {c : NatSyntax | reachable (interpretTags d c) w} = ⋃ n, {c | reachLevel (interpretTags d c) n w} := by
    ext c
    simp [reachable]
  rw [h]
  exact MeasurableSet.iUnion fun n => reachLevel_measurable d n w

/-- True well-founded validity has analytic failure, even for arbitrary
unbounded raw syntax. No condition is imposed on unused branches. -/
theorem rawInvalid_analytic : AnalyticSet {c : NatSyntax | ¬ rawValid (interpretTags d c)} := by
  let W : Set (NatSyntax × Baire) := {p | wordAt (p.2 0) = [] ∧
    ∀ n, treeStep (interpretTags d p.1) (wordAt (p.2 (n+1))) (wordAt (p.2 n))}
  have hW : MeasurableSet W := by
    have h0 : MeasurableSet {p : NatSyntax × Baire | wordAt (p.2 0) = []} :=
      ((measurable_pi_apply (0 : ℕ) : Measurable (fun b : Baire => b 0)).comp
        (measurable_snd : Measurable (Prod.snd : NatSyntax × Baire → Baire)))
        ((Set.to_countable {i : ℕ | wordAt i = []}).measurableSet)
    have h1 : MeasurableSet {p : NatSyntax × Baire |
      ∀ n, treeStep (interpretTags d p.1) (wordAt (p.2 (n+1))) (wordAt (p.2 n))} := by
      have hset : {p : NatSyntax × Baire |
          ∀ n, treeStep (interpretTags d p.1) (wordAt (p.2 (n+1))) (wordAt (p.2 n))} =
          ⋂ n, ⋃ i : ℕ, ⋃ j : ℕ,
            {p : NatSyntax × Baire | p.2 (n+1) = i} ∩
            {p : NatSyntax × Baire | p.2 n = j} ∩
            (Prod.fst ⁻¹' {c : NatSyntax | treeStep (interpretTags d c) (wordAt i) (wordAt j)}) := by
        ext p
        simp
      rw [hset]
      refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
        ((?_ : MeasurableSet {p : NatSyntax × Baire | p.2 (n+1) = i}).inter
          (?_ : MeasurableSet {p : NatSyntax × Baire | p.2 n = j})).inter
            (measurable_fst (fixedStep_measurable d (wordAt i) (wordAt j)))
      · exact ((measurable_pi_apply (n+1) : Measurable (fun b : Baire => b (n+1))).comp
          (measurable_snd : Measurable (Prod.snd : NatSyntax × Baire → Baire))) (measurableSet_singleton i)
      · exact ((measurable_pi_apply n : Measurable (fun b : Baire => b n)).comp
          (measurable_snd : Measurable (Prod.snd : NatSyntax × Baire → Baire))) (measurableSet_singleton j)
    exact h0.inter h1
  have he : {c : NatSyntax | ¬ rawValid (interpretTags d c)} = Prod.fst '' W := by
    ext c
    change ¬ rawValid (interpretTags d c) ↔ c ∈ Prod.fst '' W
    rw [rawValid_iff_no_chain,not_not]
    constructor
    · rintro ⟨z,hz,hstep⟩
      have hr (n : ℕ) : ∃ i, wordAt i = z n := wordAt_surjective _
      choose i hi using hr
      exact ⟨(c,i),⟨(hi 0).trans hz,fun n => by rw [hi,hi]; exact hstep n⟩,rfl⟩
    · rintro ⟨⟨_,i⟩,⟨h₀,hstep⟩,rfl⟩
      exact ⟨wordAt ∘ i,h₀,hstep⟩
  rw [he]
  exact hW.analyticSet.image_of_continuous continuous_fst

variable [Countable A]
variable {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable (base : A → Set Y) (hbase : ∀ a, MeasurableSet (base a))

include hbase in
omit [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] in
theorem truthRecord_joint_borel :
    MeasurableSet {p : (NatSyntax × Y) × Cantor |
      TruthRecord base (interpretTags d p.1.1) p.1.2 (fun w => p.2 (Encodable.encode w))} := by
  let S := (NatSyntax × Y) × Cantor
  let read (p : S) (w : List ℕ) : Bool := p.2 (Encodable.encode w)
  have raw : Measurable (fun p : S => p.1.1) := measurable_fst.comp measurable_fst
  have val (w : List ℕ) : MeasurableSet {p : S | read p w = true} :=
    ((measurable_pi_apply (Encodable.encode w) : Measurable (fun r : Cantor => r (Encodable.encode w))).comp
      (measurable_snd : Measurable (Prod.snd : S → Cantor))) (measurableSet_singleton true)
  have tag (w : List ℕ) (a : A ⊕ Bool) : MeasurableSet {p : S | interpretTags d p.1.1 w = a} :=
    raw (tag_test_measurable d w a)
  have he : {p : S | TruthRecord base (interpretTags d p.1.1) p.1.2 (read p)} =
      ⋂ w : List ℕ, {p | reachable (interpretTags d p.1.1) w →
        (∀ a, interpretTags d p.1.1 w = Sum.inl a → (read p w = true ↔ p.1.2 ∈ base a)) ∧
        (interpretTags d p.1.1 w = Sum.inr false → (read p w = true ↔ read p (w++[0]) ≠ true)) ∧
        (interpretTags d p.1.1 w = Sum.inr true → (read p w = true ↔ ∃ i, read p (w++[i]) = true))} := by
    ext p
    simp [TruthRecord]
  change MeasurableSet {p : S | TruthRecord base (interpretTags d p.1.1) p.1.2 (read p)}
  rw [he]
  apply MeasurableSet.iInter
  intro w
  have hl : MeasurableSet {p : S | ∀ a, interpretTags d p.1.1 w = Sum.inl a →
      (read p w = true ↔ p.1.2 ∈ base a)} := by
    have he :
        {p : S | ∀ a, interpretTags d p.1.1 w = Sum.inl a → (read p w = true ↔ p.1.2 ∈ base a)} =
        ⋂ a : A, {p | interpretTags d p.1.1 w = Sum.inl a → (read p w = true ↔ p.1.2 ∈ base a)} := by
      ext p
      simp
    rw [he]
    exact MeasurableSet.iInter fun a => measurable_implication (tag w (.inl a))
      (measurable_equivalence (val w) ((measurable_snd.comp measurable_fst) (hbase a)))
  have hn : MeasurableSet {p : S | interpretTags d p.1.1 w = Sum.inr false →
      (read p w = true ↔ read p (w++[0]) ≠ true)} :=
    measurable_implication (tag w (.inr false)) (measurable_equivalence (val w) (val (w++[0])).compl)
  have he' : {p : S | ∃ i : ℕ, read p (w++[i]) = true} =
      ⋃ i : ℕ, {p : S | read p (w++[i]) = true} := by ext p; simp
  have hjoin : MeasurableSet {p : S | ∃ i : ℕ, read p (w++[i]) = true} := by
    rw [he']
    exact MeasurableSet.iUnion fun i => val (w++[i])
  exact measurable_implication (raw (reachable_measurable d w))
    (hl.inter (hn.inter (measurable_implication (tag w (.inr true))
      (measurable_equivalence (val w) hjoin))))

include hbase in
theorem truthSign_analytic (b : Bool) :
    AnalyticSet {p : NatSyntax × Y |
      ∃ r : List ℕ → Bool, TruthRecord base (interpretTags d p.1) p.2 r ∧ r [] = b} := by
  let : PolishSpace Cantor := PolishSpace.mk
  let W : Set ((NatSyntax × Y) × Cantor) :=
    {q | TruthRecord base (interpretTags d q.1.1) q.1.2 (fun w => q.2 (Encodable.encode w)) ∧
      q.2 (Encodable.encode ([] : List ℕ)) = b}
  have hW : MeasurableSet W := (truthRecord_joint_borel d base hbase).inter
    (((measurable_pi_apply (Encodable.encode ([] : List ℕ)) :
      Measurable (fun r : Cantor => r (Encodable.encode ([] : List ℕ)))).comp measurable_snd)
      (measurableSet_singleton b))
  have h : {p : NatSyntax × Y |
      ∃ r : List ℕ → Bool, TruthRecord base (interpretTags d p.1) p.2 r ∧ r [] = b}
      = Prod.fst '' W := by
    ext p
    constructor
    · rintro ⟨r,hr,hs⟩
      let b' : Cantor := fun i => ((Encodable.decode i : Option (List ℕ)).map r).getD false
      have hb' (w : List ℕ) : b' (Encodable.encode w) = r w := by simp [b']
      refine ⟨(p,b'),⟨?_,(hb' []).trans hs⟩,rfl⟩
      simpa only [hb'] using hr
    · rintro ⟨⟨_,r⟩,hr,rfl⟩
      exact ⟨fun w => r (Encodable.encode w),hr⟩
  rw [h]
  exact hW.analyticSet.image_of_continuous continuous_fst

end

section
variable {A : Type u} {Y : Type v} (base : A → Set Y)

theorem truthPositive_iff {c : Syntax A} (h : rawValid c) (y : Y) :
    (∃ r : List ℕ → Bool, TruthRecord base c y r ∧ r [] = true) ↔
      y ∈ decodeAt base c [] h := by
  constructor
  · rintro ⟨r,hr,ht⟩
    exact (truthRecord_correct hr (reachable_root c) h).mp ht
  · intro hy
    obtain ⟨r,hr⟩ := exists_truthRecord base c h y
    exact ⟨r,hr,(truthRecord_correct hr (reachable_root c) h).mpr hy⟩

theorem truthNegative_iff {c : Syntax A} (h : rawValid c) (y : Y) :
    (∃ r : List ℕ → Bool, TruthRecord base c y r ∧ r [] = false) ↔
      y ∉ decodeAt base c [] h := by
  constructor
  · rintro ⟨r,hr,ht⟩ hy
    have he := (truthRecord_correct hr (reachable_root c) h).mpr hy
    rw [ht] at he
    contradiction
  · intro hy
    obtain ⟨r,hr⟩ := exists_truthRecord base c h y
    exact ⟨r,hr,Bool.eq_false_iff.mpr ((truthRecord_correct hr (reachable_root c) h).not.mpr hy)⟩

end

#print axioms rawInvalid_analytic
#print axioms truthSign_analytic
#print axioms truthPositive_iff
#print axioms truthNegative_iff
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictRawPairStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory
open InvariantsUniversality.HKLColoring (analytic_inter)
open scoped Topology Classical


theorem decodeAt_measurable {A : Type u} {Y : Type v} [MeasurableSpace Y]
    (base : A → Set Y) (hb : ∀ a, MeasurableSet (base a))
    {c : Syntax A} {w : List ℕ} (hv : Acc (treeStep c) w) :
    MeasurableSet (decodeAt base c w hv) := by
  induction hv with
  | intro w h ih =>
    rcases hc : c w with a | _ | _
    · rw [decodeAt_leaf _ _ hc]
      exact hb a
    · rw [decodeAt_negate _ _ hc]
      exact (ih _ ⟨0,rfl,Or.inr ⟨hc,rfl⟩⟩).compl
    · rw [decodeAt_join _ _ hc]
      exact MeasurableSet.iUnion fun i => ih _ ⟨i,rfl,Or.inl hc⟩

abbrev PairCode := NatSyntax × NatSyntax

abbrev Signed {A : Type u} {Y : Type v} (d : ℕ → A ⊕ Bool) (base : A → Set Y)
    (b : Bool) (c : NatSyntax) (y : Y) : Prop :=
  ∃ r : List ℕ → Bool, TruthRecord base (interpretTags d c) y r ∧ r [] = b

theorem signed_test_analytic {A : Type u} [Countable A] {Y : Type v}
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {P : Type w} [TopologicalSpace P] [PolishSpace P] {tag : P → NatSyntax}
    {pt : P → Y} (hTag : Continuous tag) (hPt : Continuous pt)
    (d : ℕ → A ⊕ Bool) (base : A → Set Y) (hbase : ∀ a, MeasurableSet (base a)) (s : Bool) :
    AnalyticSet {p : P | Signed d base s (tag p) (pt p)} :=
  (truthSign_analytic d base hbase s).preimage (hTag.prodMk hPt)

theorem analytic_union_exact {X : Type u} [TopologicalSpace X]
    {A B : Set X} (hA : AnalyticSet A) (hB : AnalyticSet B) : AnalyticSet (A ∪ B) := by
  rw [show A ∪ B = ⋃ b : Bool, if b then A else B by ext x; simp; tauto]
  exact AnalyticSet.iUnion fun b => by cases b <;> simp_all

section
variable {X : Type u} {Y : Type v} {A : Type w} {B : Type t}
    (e : ℕ → A ⊕ Bool) (p : ℕ → B ⊕ Bool)
    (E : A → Set (X × X)) (P : B → Set (X × Y))

def BadRefl : Set PairCode := {c | ∃ x : X, Signed e E false c.1 (x,x)}

def BadSym : Set PairCode := {c | ∃ x y : X,
  Signed e E true c.1 (x,y) ∧ Signed e E false c.1 (y,x)}

def BadTrans : Set PairCode := {c | ∃ x y z : X,
  Signed e E true c.1 (x,y) ∧ Signed e E true c.1 (y,z) ∧ Signed e E false c.1 (x,z)}

def BadInvariant : Set PairCode := {c | ∃ x y : X, ∃ a : Y,
  Signed e E true c.1 (x,y) ∧ Signed p P true c.2 (x,a) ∧ Signed p P false c.2 (y,a)}

def WellFormedPair : Set PairCode :=
  {c | ∃ (hE : rawValid (interpretTags e c.1)) (hP : rawValid (interpretTags p c.2)),
    Equivalence (fun x y => (x,y) ∈ decodeAt E (interpretTags e c.1) [] hE) ∧
      ∀ x y a, (x,y) ∈ decodeAt E (interpretTags e c.1) [] hE →
        ((x,a) ∈ decodeAt P (interpretTags p c.2) [] hP ↔
          (y,a) ∈ decodeAt P (interpretTags p c.2) [] hP)}

theorem wellFormed_iff_absent_witnesses (c : PairCode) :
    c ∈ WellFormedPair e p E P ↔
      rawValid (interpretTags e c.1) ∧ rawValid (interpretTags p c.2) ∧
      c ∉ BadRefl e E ∧ c ∉ BadSym e E ∧ c ∉ BadTrans e E ∧ c ∉ BadInvariant e p E P := by
  constructor
  · rintro ⟨hE,hP,he,hp⟩
    refine ⟨hE,hP,?_,?_,?_,?_⟩
    · rintro ⟨x,hx⟩
      exact (truthNegative_iff E hE _).mp hx (he.refl x)
    · rintro ⟨x,y,hxy,hyx⟩
      exact (truthNegative_iff E hE _).mp hyx (he.symm ((truthPositive_iff E hE _).mp hxy))
    · rintro ⟨x,y,z,hxy,hyz,hxz⟩
      exact (truthNegative_iff E hE _).mp hxz
        (he.trans ((truthPositive_iff E hE _).mp hxy) ((truthPositive_iff E hE _).mp hyz))
    · rintro ⟨x,y,a,hxy,hxa,hya⟩
      exact (truthNegative_iff P hP _).mp hya
        ((hp _ _ _ ((truthPositive_iff E hE _).mp hxy)).mp ((truthPositive_iff P hP _).mp hxa))
  · rintro ⟨hE,hP,hr,hs,ht,hi⟩
    have hEq : Equivalence (fun x y => (x,y) ∈ decodeAt E (interpretTags e c.1) [] hE) := by
      refine ⟨?_,?_,?_⟩
      · intro x
        by_contra hn
        exact hr ⟨x,(truthNegative_iff E hE _).mpr hn⟩
      · intro x y hx
        by_contra hn
        exact hs ⟨x,y,(truthPositive_iff E hE _).mpr hx,(truthNegative_iff E hE _).mpr hn⟩
      · intro x y z hxy hyz
        by_contra hn
        exact ht ⟨x,y,z,(truthPositive_iff E hE _).mpr hxy,
          (truthPositive_iff E hE _).mpr hyz,(truthNegative_iff E hE _).mpr hn⟩
    refine ⟨hE,hP,hEq,fun x y a hxy => ⟨?_,?_⟩⟩
    · intro hx
      by_contra hn
      exact hi ⟨x,y,a,(truthPositive_iff E hE _).mpr hxy,
        (truthPositive_iff P hP _).mpr hx,(truthNegative_iff P hP _).mpr hn⟩
    · intro hy
      by_contra hn
      exact hi ⟨y,x,a,(truthPositive_iff E hE _).mpr (hEq.symm hxy),
        (truthPositive_iff P hP _).mpr hy,(truthNegative_iff P hP _).mpr hn⟩

variable [Countable A] [Countable B]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (hE : ∀ a, MeasurableSet (E a)) (hP : ∀ b, MeasurableSet (P b))

omit [Countable B] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
include hE in
theorem badRefl_analytic : AnalyticSet (BadRefl e E) := by
  let Z := {z : PairCode × X | Signed e E false z.1.1 (z.2,z.2)}
  have hZ : AnalyticSet Z := signed_test_analytic continuous_fst.fst
    (continuous_snd.prodMk continuous_snd) e E hE false
  have he : BadRefl e E = Prod.fst '' Z := by ext c; simp [BadRefl,Z]
  rw [he]
  exact hZ.image_of_continuous continuous_fst

omit [Countable B] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
include hE in
theorem badSym_analytic : AnalyticSet (BadSym e E) := by
  let Z := {z : PairCode × (X × X) |
    Signed e E true z.1.1 (z.2.1,z.2.2) ∧ Signed e E false z.1.1 (z.2.2,z.2.1)}
  have hZ : AnalyticSet Z := analytic_inter
    (signed_test_analytic continuous_fst.fst
      (continuous_snd.fst.prodMk continuous_snd.snd) e E hE true)
    (signed_test_analytic continuous_fst.fst
      (continuous_snd.snd.prodMk continuous_snd.fst) e E hE false)
  have he : BadSym e E = Prod.fst '' Z := by ext c; simp [BadSym,Z]
  rw [he]
  exact hZ.image_of_continuous continuous_fst

omit [Countable B] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
include hE in
theorem badTrans_analytic : AnalyticSet (BadTrans e E) := by
  let Z := {z : PairCode × (X × X × X) |
    Signed e E true z.1.1 (z.2.1,z.2.2.1) ∧ Signed e E true z.1.1 (z.2.2.1,z.2.2.2) ∧
      Signed e E false z.1.1 (z.2.1,z.2.2.2)}
  have hZ : AnalyticSet Z := analytic_inter
    (signed_test_analytic continuous_fst.fst
      (continuous_snd.fst.prodMk continuous_snd.snd.fst) e E hE true)
    (analytic_inter (signed_test_analytic continuous_fst.fst
      (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd) e E hE true)
    (signed_test_analytic continuous_fst.fst
      (continuous_snd.fst.prodMk continuous_snd.snd.snd) e E hE false))
  have he : BadTrans e E = Prod.fst '' Z := by ext c; simp [BadTrans,Z]
  rw [he]
  exact hZ.image_of_continuous continuous_fst

include hE hP in
theorem badInvariant_analytic : AnalyticSet (BadInvariant e p E P) := by
  let Z := {z : PairCode × (X × X × Y) |
    Signed e E true z.1.1 (z.2.1,z.2.2.1) ∧ Signed p P true z.1.2 (z.2.1,z.2.2.2) ∧
      Signed p P false z.1.2 (z.2.2.1,z.2.2.2)}
  have hZ : AnalyticSet Z := analytic_inter
    (signed_test_analytic continuous_fst.fst
      (continuous_snd.fst.prodMk continuous_snd.snd.fst) e E hE true)
    (analytic_inter (signed_test_analytic continuous_fst.snd
      (continuous_snd.fst.prodMk continuous_snd.snd.snd) p P hP true)
    (signed_test_analytic continuous_fst.snd
      (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd) p P hP false))
  have he : BadInvariant e p E P = Prod.fst '' Z := by ext c; simp [BadInvariant,Z]
  rw [he]
  exact hZ.image_of_continuous continuous_fst

include hE hP in
/-- The raw pairs coding an actual Borel equivalence and a Borel invariant
field pass a coanalytic consistency test. The additional Kσ/choice tests
in the printed classification are independent. -/
theorem malformed_pair_analytic : AnalyticSet (WellFormedPair e p E P)ᶜ := by
  classical
  have he : (WellFormedPair e p E P)ᶜ =
      {c | ¬ rawValid (interpretTags e c.1)} ∪ {c | ¬ rawValid (interpretTags p c.2)} ∪
      BadRefl e E ∪ BadSym e E ∪ BadTrans e E ∪ BadInvariant e p E P := by
    ext c
    simp only [mem_compl_iff,wellFormed_iff_absent_witnesses,mem_union,mem_ofPred_eq]
    tauto
  rw [he]
  have h₁ : AnalyticSet {c : PairCode | ¬ rawValid (interpretTags e c.1)} :=
    (rawInvalid_analytic e).preimage continuous_fst
  have h₂ : AnalyticSet {c : PairCode | ¬ rawValid (interpretTags p c.2)} :=
    (rawInvalid_analytic p).preimage continuous_snd
  exact analytic_union_exact (analytic_union_exact (analytic_union_exact
    (analytic_union_exact (analytic_union_exact h₁ h₂) (badRefl_analytic e E hE))
      (badSym_analytic e E hE)) (badTrans_analytic e E hE))
      (badInvariant_analytic e p E P hE hP)
end

#print axioms decodeAt_measurable
#print axioms malformed_pair_analytic
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictCodeHardnessStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory
open JPCube (Cantor)
open scoped Topology Classical

theorem matching_word_unique (w : List ℕ) {n : ℕ} (hw : w.length = n)
    {a : Baire} (ha : realizes w a) : w = prefixOf a n := by
  apply List.ext_getElem
  · simpa [prefixOf] using hw
  · intro i hi hj
    have h := ha i hi
    rw [List.getElem?_eq_getElem hi,Option.getD_some] at h
    simpa only [prefixOf,List.getElem_ofFn] using h.symm

theorem eval_stemLayer (T : TreeCode) (n d : ℕ) :
    eval basic (d+1) (stemLayer T n) = {p | T (prefixOf p.1.1 n) = true} := by
  rw [stemLayer,eval_join]
  ext p
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    by_cases hx : (wordAt i).length = n ∧ T (wordAt i) = true
    · simp only [ite_eq_left hx,eval_leaf,basic,mem_ofPred_eq] at hi
      change T (prefixOf p.1.1 n) = true
      rw [← matching_word_unique (wordAt i) hx.1 hi]
      exact hx.2
    · simp [hx,basic] at hi
  · intro h
    obtain ⟨i,hi⟩ := wordAt_surjective (prefixOf p.1.1 n)
    have hl : (prefixOf p.1.1 n).length = n := by simp [prefixOf]
    have he : realizes (prefixOf p.1.1 n) p.1.1 :=
      (realizes_prefix p.1.1 p.1.1 n).mpr fun _ _ => rfl
    refine mem_iUnion.mpr ⟨i,?_⟩
    have hT : T (prefixOf p.1.1 n) = true := h
    rw [hi,ite_eq_left ⟨hl,hT⟩,eval_leaf]
    exact he

theorem eval_branchSyntax (T : TreeCode) (d : ℕ) :
    eval basic (d+4) (branchSyntax T) = {p | OnBranch T p.1.1} := by
  simp only [branchSyntax,eval_negate,eval_join,eval_stemLayer,compl_iUnion,compl_compl]
  ext p
  simp [OnBranch]

theorem eval_e0Syntax (d : ℕ) :
    eval basic (d+4) e0Syntax = {p | TauCeti.eZero p.1.2 p.2} := by
  simp only [e0Syntax,eval_join,eval_negate,compl_iUnion]
  ext p
  simp only [mem_iUnion,mem_iInter,mem_compl_iff,mem_ofPred_eq,TauCeti.eZero_iff,
    Filter.eventually_atTop]
  exact exists_congr fun n => forall_congr' fun i => by
    by_cases h : n ≤ i <;> simp [h,basic]

theorem eval_zeroSyntax (d : ℕ) :
    eval basic (d+3) zeroSyntax = {p | p.2 = fun _ => false} := by
  simp only [zeroSyntax,eval_negate,eval_join,eval_leaf,compl_iUnion,compl_compl,basic]
  ext p
  simp only [mem_iInter,mem_ofPred_eq,funext_iff]

theorem compileField_eval (T : TreeCode) :
    eval basic 9 (compileField T) = {p | p.2 ∈ branchField T p.1} := by
  have h₁ : eval basic 8 (both (branchSyntax T) e0Syntax) =
      {p | OnBranch T p.1.1} ∩ {p | TauCeti.eZero p.1.2 p.2} := by
    rw [show (8 : ℕ) = 5+3 from rfl,eval_both]
    exact congrArg₂ (· ∩ ·) (eval_branchSyntax T 1) (eval_e0Syntax 1)
  have h₂ : eval basic 8 (both (negate (branchSyntax T)) zeroSyntax) =
      {p | OnBranch T p.1.1}ᶜ ∩ {p | p.2 = fun _ => false} := by
    rw [show (8 : ℕ) = 5+3 from rfl,eval_both]
    have he : eval basic 5 (negate (branchSyntax T)) =
        {p | OnBranch T p.1.1}ᶜ := by
      rw [show (5 : ℕ) = 4+1 from rfl,eval_negate]
      exact congrArg Set.compl (eval_branchSyntax T 0)
    exact congrArg₂ (· ∩ ·) he (eval_zeroSyntax 2)
  unfold compileField
  rw [show (9 : ℕ) = 8+1 from rfl,eval_either,h₁,h₂]
  ext p
  by_cases h : OnBranch T p.1.1 <;> simp [branchField,h]

def PositiveSyntax : Set (Syntax Atom) :=
  {c | ∃ g : Source → Cantor, Measurable g ∧
    (∀ x y, fixedRelation x y → g x = g y) ∧
    ∀ x, (x,g x) ∈ eval basic 9 c}

/-- Coanalytic hardness for the actual fixed hyperfinite input, through a
continuous family of bounded raw Boolean trees with nonempty countable
sections. No unbounded validity or effective upper bound is asserted. -/
theorem fixed_hyperfinite_code_hardness {A : Set Baire} (hA : AnalyticSet Aᶜ) :
    ∃ f : Baire → Syntax Atom, Continuous f ∧
      (∀ a, a ∈ A ↔ f a ∈ PositiveSyntax) ∧
      (∀ a, bounded 9 (f a) ∧ MeasurableSet (eval basic 9 (f a)) ∧
        (∀ x, ({z | (x,z) ∈ eval basic 9 (f a)} : Set Cantor).Nonempty ∧
          ({z | (x,z) ∈ eval basic 9 (f a)} : Set Cantor).Countable) ∧
        (∀ x y, fixedRelation x y → ∀ z,
          (x,z) ∈ eval basic 9 (f a) ↔ (y,z) ∈ eval basic 9 (f a))) := by
  obtain ⟨t,ht,he⟩ := noBranch_continuous_reduction hA
  let f := compileField ∘ Subtype.val ∘ t
  refine ⟨f,compileField_continuous.comp (continuous_subtype_val.comp ht),?_,?_⟩
  · intro a
    rw [he a]
    change NoBranch (t a).val ↔ ∃ g : Source → Cantor, Measurable g ∧
      (∀ x y, fixedRelation x y → g x = g y) ∧
      ∀ x, (x,g x) ∈ eval basic 9 (compileField (t a).val)
    rw [compileField_eval]
    exact (strictChoice_branchField_iff (t a).val).symm
  · intro a
    change bounded 9 (compileField (t a).val) ∧ _
    have hEq : eval basic 9 (f a) = {p | p.2 ∈ branchField (t a).val p.1} := compileField_eval _
    rw [hEq]
    exact ⟨compileField_bounded _, branchField_borel _,branchField_nonempty_countable _,
      fun x y e z => by change z ∈ branchField _ x ↔ z ∈ branchField _ y
                        rw [branchField_invariant _ _ _ e]⟩

#print axioms compileField_eval
#print axioms fixed_hyperfinite_code_hardness
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictRawLowerStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory
open JPCube (Cantor)
open scoped Topology Classical


def shift {A : Type u} (c : Syntax A) (w : List ℕ) : Syntax A :=
  fun q => c (w ++ q)

@[simp] theorem cut_shift {A : Type u} (c : Syntax A) (w : List ℕ) (i : ℕ) :
    cut (shift c w) i = shift c (w ++ [i]) := by
  funext p
  simp [cut,shift,List.append_assoc]

theorem acc_leaf {A : Type u} {c : Syntax A} {w : List ℕ} {a : A}
    (h : c w = Sum.inl a) : Acc (treeStep c) w := by
  constructor
  rintro v ⟨i,he,hh⟩
  simp [h,permitted] at hh

theorem bounded_decode {A : Type u} {Y : Type v} (base : A → Set Y)
    (c : Syntax A) (d : ℕ) (w : List ℕ) (h : bounded d (shift c w)) :
    ∃ hr : Acc (treeStep c) w, decodeAt base c w hr = eval base d (shift c w) := by
  induction d generalizing w with
  | zero =>
    obtain ⟨a,ha⟩ := h
    have hc : c w = Sum.inl a := by simpa [shift] using ha
    exact ⟨acc_leaf hc,by rw [decodeAt_leaf _ _ hc]; simp [eval,ha]⟩
  | succ d ih =>
    rcases hc : c w with a | _ | _
    · have hc' : shift c w [] = Sum.inl a := by simpa [shift] using hc
      exact ⟨acc_leaf hc,by rw [decodeAt_leaf _ _ hc]; simp [eval,hc']⟩
    · have hc' : shift c w [] = Sum.inr false := by simpa [shift] using hc
      have hd : bounded d (shift c (w++[0])) := by
        simpa only [bounded,hc',cut_shift] using h
      obtain ⟨hA,hEq⟩ := ih _ hd
      have hr : Acc (treeStep c) w := .intro w (fun v hv => by
        obtain ⟨i,rfl,he⟩ := hv
        have hi : i=0 := by simpa [permitted,hc] using he
        simpa only [hi] using hA)
      refine ⟨hr,?_⟩
      rw [decodeAt_negate _ _ hc,hEq]
      simp only [eval,hc',cut_shift]
    · have hc' : shift c w [] = Sum.inr true := by simpa [shift] using hc
      have hd (i : ℕ) : bounded d (shift c (w++[i])) := by
        have hq : ∀ i, bounded d (cut (shift c w) i) := by simpa only [bounded,hc'] using h
        simpa only [cut_shift] using hq i
      choose hA hEq using fun i => ih _ (hd i)
      have hr : Acc (treeStep c) w := .intro w (fun v hv => by
        obtain ⟨i,rfl,_⟩ := hv
        exact hA i)
      refine ⟨hr,?_⟩
      rw [decodeAt_join _ _ hc]
      simp only [hEq,eval,hc',cut_shift]

theorem bounded_is_actual_valid {A : Type u} {Y : Type v} (base : A → Set Y)
    (c : Syntax A) (d : ℕ) (h : bounded d c) :
    ∃ hv : rawValid c, decodeAt base c [] hv = eval base d c := bounded_decode base c d [] h

theorem basic_isClopen (a : Atom) : IsClopen (basic a) := by
  cases a with
  | empty => exact isClopen_empty
  | pre w =>
    have he : basic (.pre w) = (fun p : Source × Cantor => p.1.1) ⁻¹'
        PiNat.cylinder (fun i => w[i]?.getD 0) w.length := by
      ext p
      exact PiNat.mem_cylinder_iff.symm
    rw [he]
    let b : Baire := fun i => w[i]?.getD 0
    have hC : IsClosed (PiNat.cylinder b w.length) := by
      rw [show PiNat.cylinder b w.length =
        ⋂ i < w.length, (fun x : Baire => x i) ⁻¹' {b i} by
          ext x; simp [PiNat.mem_cylinder_iff]]
      exact isClosed_iInter fun i => isClosed_iInter (fun _ => isClosed_singleton.preimage
        (continuous_apply i))
    exact ⟨hC.preimage continuous_fst.fst,
      (PiNat.isOpen_cylinder (fun _ => ℕ) _ _).preimage continuous_fst.fst⟩
  | bitEq i =>
    have hf : Continuous (fun p : Source × Cantor => (p.1.2 i,p.2 i)) :=
      ((continuous_apply i).comp continuous_fst.snd).prodMk
        ((continuous_apply i).comp continuous_snd)
    exact ⟨(isClosed_discrete {p : Bool × Bool | p.1 = p.2}).preimage hf,
      (isOpen_discrete {p : Bool × Bool | p.1 = p.2}).preimage hf⟩
  | bitZero i =>
    have h : Continuous (fun p : Source × Cantor => p.2 i) :=
      (continuous_apply i).comp continuous_snd
    exact ⟨isClosed_singleton.preimage h,(isOpen_discrete {false}).preimage h⟩

def encodeAtom : Atom → ℕ
  | .empty => 0
  | .pre w => Nat.pair 0 (Encodable.encode w) + 1
  | .bitEq i => Nat.pair 1 i + 1
  | .bitZero i => Nat.pair 2 i + 1

def decodeAtom : ℕ → Atom
  | 0 => .empty
  | n+1 => match Nat.unpair n with
    | (0,i) => .pre (wordAt i)
    | (1,i) => .bitEq i
    | (2,i) => .bitZero i
    | _ => .empty

theorem decodeAtom_encodeAtom (a : Atom) : decodeAtom (encodeAtom a) = a := by
  cases a <;> simp [encodeAtom,decodeAtom,wordAt,Nat.unpair_pair]

def encodeTag : Atom ⊕ Bool → ℕ
  | .inl a => encodeAtom a + 2
  | .inr false => 0
  | .inr true => 1

def decodeTag : ℕ → Atom ⊕ Bool
  | 0 => .inr false
  | 1 => .inr true
  | n+2 => .inl (decodeAtom n)

theorem decodeTag_encodeTag (a : Atom ⊕ Bool) : decodeTag (encodeTag a) = a := by
  rcases a with a | _ | _ <;> simp [encodeTag,decodeTag,decodeAtom_encodeAtom]

def numericPack (c : Syntax Atom) : NatSyntax :=
  fun n => encodeTag (c (wordAt n))

theorem numericPack_continuous : Continuous numericPack :=
  continuous_pi fun n => (continuous_of_discreteTopology (f := encodeTag)).comp
    (continuous_apply (wordAt n))

theorem numericPack_interpret (c : Syntax Atom) :
    interpretTags decodeTag (numericPack c) = c := by
  funext w
  simp [interpretTags,numericPack,wordAt,decodeTag_encodeTag]

/-- The printed positive-code hardness on an actual unbounded code universe:
the reduction lands in its rank-nine clopen-syntax fragment, but all readings
use the very same accessible-tree interpreter as arbitrary input codes. -/
theorem fixed_hyperfinite_raw_code_hardness {A : Set Baire} (hA : AnalyticSet Aᶜ) :
    ∃ f : Baire → NatSyntax, Continuous f ∧
      ∀ a, ∃ hv : rawValid (interpretTags decodeTag (f a)),
      (a ∈ A ↔
        ∃ g : Source → Cantor, Measurable g ∧
          (∀ x y, fixedRelation x y → g x = g y) ∧
          (∀ x, (x,g x) ∈ decodeAt basic (interpretTags decodeTag (f a)) [] hv)) ∧
      MeasurableSet (decodeAt basic (interpretTags decodeTag (f a)) [] hv) ∧
      (∀ x, ({z | (x,z) ∈ decodeAt basic (interpretTags decodeTag (f a)) [] hv} : Set Cantor).Nonempty ∧
        ({z | (x,z) ∈ decodeAt basic (interpretTags decodeTag (f a)) [] hv} : Set Cantor).Countable) ∧
      (∀ x y, fixedRelation x y → ∀ z,
        (x,z) ∈ decodeAt basic (interpretTags decodeTag (f a)) [] hv ↔
          (y,z) ∈ decodeAt basic (interpretTags decodeTag (f a)) [] hv) := by
  obtain ⟨g,hg,hab,hdeg⟩ := fixed_hyperfinite_code_hardness hA
  refine ⟨numericPack ∘ g,numericPack_continuous.comp hg,fun a => ?_⟩
  have he : interpretTags decodeTag ((numericPack ∘ g) a) = g a := numericPack_interpret _
  rw [he]
  obtain ⟨hh,hK,hcard,hinv⟩ := hdeg a
  obtain ⟨hv,hy⟩ := bounded_is_actual_valid basic (g a) 9 hh
  refine ⟨hv,?_⟩
  rw [hy]
  exact ⟨hab a,hK,hcard,hinv⟩

#print axioms bounded_is_actual_valid
#print axioms fixed_hyperfinite_raw_code_hardness
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictFixedPairLowerStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory
open scoped Topology Classical

abbrev PairAtom := Option (Bool × ℕ)

def pairBasic : PairAtom → Set (Source × Source)
  | none => ∅
  | some (false,i) => {p | p.1.1 i = p.2.1 i}
  | some (true,i) => {p | p.1.2 i = p.2.2 i}

def firstEquality : Syntax PairAtom :=
  negate (join fun i => negate (leaf (some (false,i))))

def secondEventual : Syntax PairAtom :=
  join fun n => negate (join fun i =>
    if n ≤ i then negate (leaf (some (true,i))) else leaf none)

def fixedPairSyntax : Syntax PairAtom := both firstEquality secondEventual

theorem pairBasic_clopen (a : PairAtom) : IsClopen (pairBasic a) := by
  rcases a with _ | ⟨_ | _,i⟩
  · exact isClopen_empty
  · let f : Source × Source → ℕ × ℕ := fun p => (p.1.1 i,p.2.1 i)
    have hf : Continuous f := ((continuous_apply i).comp continuous_fst.fst).prodMk
      ((continuous_apply i).comp continuous_snd.fst)
    exact ⟨(isClosed_discrete {q : ℕ × ℕ | q.1 = q.2}).preimage hf,
      (isOpen_discrete {q : ℕ × ℕ | q.1 = q.2}).preimage hf⟩
  · let f : Source × Source → Bool × Bool := fun p => (p.1.2 i,p.2.2 i)
    have hf : Continuous f := ((continuous_apply i).comp continuous_fst.snd).prodMk
      ((continuous_apply i).comp continuous_snd.snd)
    exact ⟨(isClosed_discrete {q : Bool × Bool | q.1 = q.2}).preimage hf,
      (isOpen_discrete {q : Bool × Bool | q.1 = q.2}).preimage hf⟩

theorem eval_firstEquality (d : ℕ) :
    eval pairBasic (d+3) firstEquality = {p | p.1.1 = p.2.1} := by
  simp only [firstEquality,eval_negate,eval_join,eval_leaf,compl_iUnion,compl_compl,pairBasic]
  ext p
  simp [funext_iff]

theorem eval_secondEventual (d : ℕ) :
    eval pairBasic (d+4) secondEventual = {p | TauCeti.eZero p.1.2 p.2.2} := by
  simp only [secondEventual,eval_join,eval_negate,compl_iUnion]
  ext p
  simp only [mem_iUnion,mem_iInter,mem_compl_iff,mem_ofPred_eq,TauCeti.eZero_iff,
    Filter.eventually_atTop]
  exact exists_congr fun n => forall_congr' fun i => by
    by_cases h : n ≤ i <;> simp [h,pairBasic]

theorem fixedPairSyntax_bounded : bounded 7 fixedPairSyntax := by
  apply bounded_both
  · exact bounded_negate (bounded_join fun _ => bounded_negate (bounded_leaf _ _))
  · refine bounded_join fun n => bounded_negate (bounded_join fun i => ?_)
    by_cases h : n ≤ i
    · rw [ite_eq_left h]
      exact bounded_negate (bounded_leaf _ _)
    · rw [ite_eq_right h]
      exact bounded_leaf _ _

theorem fixedPairSyntax_eval :
    eval pairBasic 7 fixedPairSyntax = {p | fixedRelation p.1 p.2} := by
  change eval pairBasic (4+3) (both firstEquality secondEventual) = _
  rw [eval_both,eval_firstEquality 1,eval_secondEventual 0]
  rfl

def encodePairTag : PairAtom ⊕ Bool → ℕ
  | .inl a => Encodable.encode a + 2
  | .inr false => 0
  | .inr true => 1

def decodePairTag : ℕ → PairAtom ⊕ Bool
  | 0 => .inr false
  | 1 => .inr true
  | n+2 => .inl ((Encodable.decode n : Option PairAtom).getD none)

theorem decodePairTag_encodePairTag (a : PairAtom ⊕ Bool) :
    decodePairTag (encodePairTag a) = a := by
  rcases a with a | _ | _ <;> simp [encodePairTag,decodePairTag]

def fixedRawPair : NatSyntax := fun n => encodePairTag (fixedPairSyntax (wordAt n))

theorem fixedRawPair_interpret : interpretTags decodePairTag fixedRawPair = fixedPairSyntax := by
  funext w
  simp [interpretTags,fixedRawPair,wordAt,decodePairTag_encodePairTag]

theorem fixedRawPair_valid :
    ∃ hv : rawValid (interpretTags decodePairTag fixedRawPair),
      decodeAt pairBasic (interpretTags decodePairTag fixedRawPair) [] hv =
        {p | fixedRelation p.1 p.2} := by
  rw [fixedRawPair_interpret]
  obtain ⟨hv,he⟩ := bounded_is_actual_valid pairBasic fixedPairSyntax 7 fixedPairSyntax_bounded
  exact ⟨hv,he.trans fixedPairSyntax_eval⟩

/-- Attach the literal constant equivalence code to the varying field
code, so the lower reduction takes values in the actual pair-code syntax. -/
theorem fixed_hyperfinite_actual_pair_hardness {A : Set Baire} (hA : AnalyticSet Aᶜ) :
    ∃ f : Baire → PairCode, Continuous f ∧ (∀ a, (f a).1 = fixedRawPair) ∧
      ∀ a, f a ∈ WellFormedPair decodePairTag decodeTag pairBasic basic ∧
      ∃ hP : rawValid (interpretTags decodeTag (f a).2),
        (a ∈ A ↔
          ∃ g : Source → JPCube.Cantor, Measurable g ∧
            (∀ x y, fixedRelation x y → g x = g y) ∧
            (∀ x, (x,g x) ∈ decodeAt basic (interpretTags decodeTag (f a).2) [] hP)) ∧
        ∀ x, ({z | (x,z) ∈ decodeAt basic (interpretTags decodeTag (f a).2) [] hP} :
          Set JPCube.Cantor).Nonempty ∧
          ({z | (x,z) ∈ decodeAt basic (interpretTags decodeTag (f a).2) [] hP} :
            Set JPCube.Cantor).Countable := by
  obtain ⟨f,hf,hh⟩ := fixed_hyperfinite_raw_code_hardness hA
  obtain ⟨hE,hEv⟩ := fixedRawPair_valid
  refine ⟨fun a => (fixedRawPair,f a),continuous_const.prodMk hf,fun _ => rfl,?_⟩
  intro a
  obtain ⟨hP,ha,_,hc,hi⟩ := hh a
  refine ⟨?_,hP,ha,hc⟩
  refine ⟨hE,hP,?_,?_⟩
  · change Equivalence (fun x y => (x,y) ∈ decodeAt pairBasic (interpretTags decodePairTag fixedRawPair) [] hE)
    rw [hEv]
    exact fixedRelation.iseqv
  · change ∀ x y z, (x,y) ∈ decodeAt pairBasic (interpretTags decodePairTag fixedRawPair) [] hE → _
    rw [hEv]
    intro x y z hxy
    exact hi x y hxy z

#print axioms fixedRawPair_valid
#print axioms fixed_hyperfinite_actual_pair_hardness
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictHardnessBaireTransportStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory TopologicalSpace
open JPCube (Cantor)
open scoped Classical

def decodeSource (x : Baire) : Source :=
  (fun i => x i/2,fun i => decide (x i%2=1))

def encodeSource (x : Source) : Baire :=
  fun i => 2*x.1 i + if x.2 i then 1 else 0

@[simp] theorem decode_encodeSource (x : Source) : decodeSource (encodeSource x)=x := by
  apply Prod.ext
  · funext i
    change (2*x.1 i + if x.2 i then 1 else 0)/2 = x.1 i
    cases h : x.2 i <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  · funext i
    change decide ((2*x.1 i + if x.2 i then 1 else 0)%2=1)=x.2 i
    cases h : x.2 i
    · apply decide_eq_false
      simp only [Bool.false_eq_true,ite_false]
      omega
    · apply decide_eq_true
      simp only [ite_true]
      omega

@[simp] theorem encode_decodeSource (x : Baire) : encodeSource (decodeSource x)=x := by
  funext i
  change 2*(x i/2) + (if decide (x i%2=1) then 1 else 0) = x i
  by_cases h : x i%2=1
  · simp only [h,decide_true,ite_true]
    omega
  · simp only [h,decide_false,Bool.false_eq_true,ite_false]
    omega

theorem decodeSource_continuous : Continuous decodeSource := by
  apply Continuous.prodMk
  · exact continuous_pi fun i =>
      (continuous_of_discreteTopology (f:=fun n : ℕ => n/2)).comp (continuous_apply i)
  · exact continuous_pi fun i =>
      (continuous_of_discreteTopology (f:=fun n : ℕ => decide (n%2=1))).comp (continuous_apply i)

theorem encodeSource_continuous : Continuous encodeSource := by
  apply continuous_pi
  intro i
  let f (y : ℕ×Bool) : ℕ := 2*y.1 + if y.2 then 1 else 0
  have h : Continuous (fun x : Source => (x.1 i,x.2 i)) :=
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
  exact (continuous_of_discreteTopology (f:=f)).comp h

def decodeBits (x : Baire) : Cantor := fun i => decide (x i=1)
def encodeBits (x : Cantor) : Baire := fun i => if x i then 1 else 0
def Bits : Set Baire := {x | ∀ i, x i<2}

@[simp] theorem decode_encodeBits (x : Cantor) : decodeBits (encodeBits x)=x := by
  funext i
  have h (b : Bool) : decide ((if b then (1:ℕ) else 0)=1)=b := by
    cases b <;> decide
  exact h (x i)

theorem encodeBits_into (x : Cantor) : encodeBits x∈Bits := by
  intro i
  change (if x i then 1 else 0)<2
  cases x i <;> decide

theorem encode_decodeBits {x : Baire} (hx : x∈Bits) : encodeBits (decodeBits x)=x := by
  funext i
  change (if decide (x i=1) then 1 else 0)=x i
  have h := hx i
  by_cases h1 : x i=1
  · simp [h1]
  · have h0 : x i=0 := by omega
    simp [h0]

theorem decodeBits_continuous : Continuous decodeBits :=
  continuous_pi fun i => (continuous_of_discreteTopology (f:=fun n : ℕ => decide (n=1))).comp (continuous_apply i)

theorem encodeBits_continuous : Continuous encodeBits :=
  continuous_pi fun i => (continuous_of_discreteTopology (f:=fun b : Bool => if b then (1:ℕ) else 0)).comp (continuous_apply i)

theorem Bits_closed : IsClosed Bits := by
  rw [show Bits = ⋂ i : ℕ, (fun z : Baire => z i) ⁻¹' {n : ℕ | n<2} by ext x; simp [Bits]]
  exact isClosed_iInter fun i => (isClosed_discrete _).preimage (continuous_apply i)

def fixedBaireRelation : Setoid Baire := Setoid.comap decodeSource fixedRelation

theorem fixedBaireRelation_hyperfinite : DJK.Hyperfinite fixedBaireRelation := by
  obtain ⟨F,hmono,hB,hFin,hRel⟩ := fixedRelation_hyperfinite
  refine ⟨fun n => Setoid.comap decodeSource (F n),fun _ _ h _ _ hxy => hmono h hxy,?_ ,?_ ,?_⟩
  · intro n
    exact ((decodeSource_continuous.measurable.comp measurable_fst).prodMk
      (decodeSource_continuous.measurable.comp measurable_snd)) (hB n)
  · intro n x
    exact (hFin n (decodeSource x)).preimage (Function.LeftInverse.injective encode_decodeSource).injOn
  · intro x y
    exact hRel (decodeSource x) (decodeSource y)

#print axioms fixedBaireRelation_hyperfinite
end InvariantsUniversality.CompactIncompatibility.TreeLower

-- exact source: IUCompactConflictPairedSeparatorStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.PairedSeparator
open Set Function MeasureTheory
open scoped Classical

abbrev Flags := (List ℕ × List ℕ) → Bool

structure State where
  point : List ℕ
  left : List ℕ
  right : List ℕ

def root : State := ⟨[],[],[]⟩

def advance (a : State) (i j k : ℕ) : State :=
  ⟨a.point ++ [i],a.left ++ [j],a.right ++ [k]⟩

def Step (T S : Flags) (b a : State) : Prop :=
  T (a.point,a.left)=true ∧ S (a.point,a.right)=true ∧ ∃ i j k, b = advance a i j k

def Projection (T : Flags) : Set Baire :=
  {x | ∃ y : Baire, ∀ n, T (prefixOf x n,prefixOf y n) = true}

theorem prefixOf_succ (a : Baire) (n : ℕ) :
    prefixOf a (n+1) = prefixOf a n ++ [a n] := by
  simpa only [prefixOf,List.concat_eq_append,Fin.val_castSucc,Fin.val_last] using
    (List.ofFn_succ' (fun i : Fin (n+1) => a i.val))

/-- A pair of literal tree oracles is synchronized at a common point,
with independent left and right witness streams. Disjoint projections
make the reachable pair protocol well-founded without any rank input. -/
theorem synchronized_root_accessible (T S : Flags)
    (h : Disjoint (Projection T) (Projection S)) : Acc (Step T S) root := by
  by_contra ha
  obtain ⟨a,ha0,haS⟩ := not_acc_iff_exists_descending_chain.mp ha
  have hT (n : ℕ) : T ((a n).point,(a n).left) = true := (haS n).1
  have hS (n : ℕ) : S ((a n).point,(a n).right) = true := (haS n).2.1
  choose x y z he using fun n => (haS n).2.2
  have hs (n : ℕ) : a n = ⟨prefixOf x n,prefixOf y n,prefixOf z n⟩ := by
    induction n with
    | zero => simpa [root,prefixOf] using ha0
    | succ n ih => rw [he n,ih,prefixOf_succ,prefixOf_succ,prefixOf_succ]; rfl
  exact (Set.disjoint_left.mp h)
    ⟨y,fun n => by simpa only [hs n] using hT n⟩
    ⟨z,fun n => by simpa only [hs n] using hS n⟩

theorem advance_step {T S : Flags} {a : State}
    (hT : T (a.point,a.left)=true) (hS : S (a.point,a.right)=true) (i j k : ℕ) :
    Step T S (advance a i j k) a := ⟨hT,hS,i,j,k,rfl⟩

/-- Explicit separator protocol: one real digit, one left witness digit,
all right witness digits. All lookups before descent are finite oracle
queries. This evaluation lemma precedes any claim about a numeric compiler. -/
noncomputable def separateAt (T S : Flags) (a : State) (ha : Acc (Step T S) a) : Set Baire :=
  ha.recOn (motive := fun _ _ => Set Baire) fun b _ rec =>
    if hT : T (b.point,b.left)=true then
      if hS : S (b.point,b.right)=true then
        ⋃ i : ℕ, {x : Baire | x b.point.length = i} ∩
          ⋃ j : ℕ, ⋂ k : ℕ, rec (advance b i j k) (advance_step hT hS i j k)
      else univ
    else ∅

theorem separateAt_eq {T S : Flags} {a : State} (ha : Acc (Step T S) a) :
    separateAt T S a ha =
      if hT : T (a.point,a.left)=true then
        if hS : S (a.point,a.right)=true then
          ⋃ i : ℕ, {x : Baire | x a.point.length = i} ∩
            ⋃ j : ℕ, ⋂ k : ℕ, separateAt T S (advance a i j k) (ha.inv (advance_step hT hS i j k))
        else univ
      else ∅ := by
  cases ha
  rfl

theorem separateAt_borel {T S : Flags} {a : State} (ha : Acc (Step T S) a) :
    MeasurableSet (separateAt T S a ha) := by
  induction ha with
  | intro a h ih =>
    rw [separateAt_eq]
    split
    · rename_i hT
      split
      · rename_i hS
        refine MeasurableSet.iUnion fun i => MeasurableSet.inter ?_
          (MeasurableSet.iUnion fun j => MeasurableSet.iInter fun k =>
            ih _ (advance_step hT hS i j k))
        change MeasurableSet ((fun x : Baire => x a.point.length) ⁻¹' ({i}:Set ℕ))
        exact (measurable_pi_apply a.point.length) (measurableSet_singleton i)
      · exact MeasurableSet.univ
    · exact MeasurableSet.empty

theorem separateAt_accepts_left {T S : Flags} {a : State} (ha : Acc (Step T S) a)
    (x y : Baire) (hT : ∀ n, T (prefixOf x n,prefixOf y n)=true) :
    ∀ m, a.point=prefixOf x m → a.left=prefixOf y m → x ∈ separateAt T S a ha := by
  induction ha with
  | intro a h ih =>
    intro m hm hr
    have hTa : T (a.point,a.left)=true := by rw [hm,hr]; exact hT m
    have hl : a.point.length = m := by simp [hm,prefixOf]
    rw [separateAt_eq,dite_eq_left hTa]
    split
    · rename_i hSa
      refine mem_iUnion.mpr ⟨x m,?_⟩
      refine ⟨by simp [hl],mem_iUnion.mpr ⟨y m,mem_iInter.mpr fun k => ?_⟩⟩
      exact ih _ (advance_step hTa hSa (x m) (y m) k) (m+1)
        (by simp only [advance,hm,prefixOf_succ]) (by simp only [advance,hr,prefixOf_succ])
    · trivial

theorem separateAt_rejects_right {T S : Flags} {a : State} (ha : Acc (Step T S) a)
    (x z : Baire) (hS : ∀ n, S (prefixOf x n,prefixOf z n)=true) :
    ∀ m, a.point=prefixOf x m → a.right=prefixOf z m → x ∉ separateAt T S a ha := by
  induction ha with
  | intro a h ih =>
    intro m hm hr
    have hSa : S (a.point,a.right)=true := by rw [hm,hr]; exact hS m
    have hl : a.point.length = m := by simp [hm,prefixOf]
    rw [separateAt_eq]
    split
    · rename_i hTa
      intro hx
      obtain ⟨i,hi,hrest⟩ := mem_iUnion.mp hx
      change x a.point.length = i at hi
      rw [hl] at hi
      obtain ⟨j,hj⟩ := mem_iUnion.mp hrest
      exact ih _ (advance_step hTa hSa i j (z m)) (m+1)
        (by simp only [advance,hm,prefixOf_succ,hi]) (by simp only [advance,hr,prefixOf_succ])
        (mem_iInter.mp hj (z m))
    · exact notMem_empty x

theorem explicit_paired_tree_separator (T S : Flags)
    (h : Disjoint (Projection T) (Projection S)) :
    ∃ V : Set Baire, MeasurableSet V ∧ Projection T ⊆ V ∧ Disjoint (Projection S) V := by
  let ha := synchronized_root_accessible T S h
  refine ⟨separateAt T S root ha,separateAt_borel ha,?_,?_⟩
  · rintro x ⟨y,hy⟩
    exact separateAt_accepts_left ha x y hy 0 rfl rfl
  · rw [Set.disjoint_left]
    rintro x ⟨z,hz⟩
    exact separateAt_rejects_right ha x z hz 0 rfl rfl

#print axioms synchronized_root_accessible
#print axioms explicit_paired_tree_separator
end InvariantsUniversality.CompactIncompatibility.TreeLower.PairedSeparator


-- exact source: IUCompactConflictRawCombinatorsStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function
open scoped Classical

theorem raw_cut_step {A : Type u} (c : Syntax A) (i : ℕ) (p q : List ℕ) :
    treeStep c (i::p) (i::q) ↔ treeStep (cut c i) p q := by
  simp [treeStep,permitted,cut]

theorem raw_acc_embed_cut {A : Type u} (c : Syntax A) (i : ℕ)
    {p : List ℕ} (h : Acc (treeStep (cut c i)) p) : Acc (treeStep c) (i::p) := by
  induction h with
  | intro p _ ih =>
    constructor
    intro t ht
    obtain ⟨j,rfl,hj⟩ := ht
    exact ih _ ⟨j,rfl,hj⟩

theorem raw_valid_leaf {A : Type u} (a : A) : rawValid (leaf a) := by
  constructor
  intro p hp
  simp [treeStep,permitted,leaf] at hp

theorem raw_valid_negate {A : Type u} {a : Syntax A} (ha : rawValid a) : rawValid (negate a) := by
  constructor
  intro p hp
  obtain ⟨j,rfl,hj⟩ := hp
  have hj0 : j=0 := by simpa [permitted,negate] using hj
  subst j
  exact raw_acc_embed_cut (negate a) 0 ha

theorem raw_valid_join {A : Type u} {a : ℕ → Syntax A} (ha : ∀ i, rawValid (a i)) :
    rawValid (join a) := by
  constructor
  intro p hp
  obtain ⟨j,rfl,_⟩ := hp
  exact raw_acc_embed_cut (join a) j (ha j)

theorem raw_valid_either {A : Type u} {a b : Syntax A} (ha : rawValid a) (hb : rawValid b) :
    rawValid (either a b) := by
  apply raw_valid_join
  intro i
  by_cases hi : i=0 <;> simp [hi,ha,hb]

theorem raw_valid_both {A : Type u} {a b : Syntax A} (ha : rawValid a) (hb : rawValid b) :
    rawValid (both a b) :=
  raw_valid_negate (raw_valid_either (raw_valid_negate ha) (raw_valid_negate hb))

theorem decode_cut {A : Type u} {Y : Type v} (base : A → Set Y)
    (c : Syntax A) (i : ℕ) {p : List ℕ} (h : Acc (treeStep (cut c i)) p) :
    decodeAt base c (i::p) (raw_acc_embed_cut c i h) = decodeAt base (cut c i) p h := by
  induction h with
  | intro p h ih =>
    rcases hp : c (i::p) with a | _ | _
    · rw [decodeAt_leaf _ _ hp,decodeAt_leaf _ _ (show cut c i p = .inl a from hp)]
    · rw [decodeAt_negate _ _ hp,decodeAt_negate _ _ (show cut c i p = .inr false from hp)]
      exact congrArg (fun a : Set Y => aᶜ) (ih _ ⟨0,rfl,Or.inr ⟨hp,rfl⟩⟩)
    · rw [decodeAt_join _ _ hp,decodeAt_join _ _ (show cut c i p = .inr true from hp)]
      exact iUnion_congr fun j => ih _ ⟨j,rfl,Or.inl hp⟩

noncomputable def decodeRoot {A : Type u} {Y : Type v} (base : A → Set Y)
    (c : Syntax A) (h : rawValid c) : Set Y := decodeAt base c [] h

@[simp] theorem decodeRoot_leaf {A : Type u} {Y : Type v} (base : A → Set Y) (a : A) :
    decodeRoot base (leaf a) (raw_valid_leaf a) = base a :=
  decodeAt_leaf _ _ rfl

@[simp] theorem decodeRoot_negate {A : Type u} {Y : Type v} (base : A → Set Y)
    (a : Syntax A) (ha : rawValid a) :
    decodeRoot base (negate a) (raw_valid_negate ha) = (decodeRoot base a ha)ᶜ := by
  exact (decodeAt_negate base (show Acc (treeStep (negate a)) [] from raw_valid_negate ha) rfl).trans
    (congrArg (fun S : Set Y => Sᶜ) (decode_cut base (negate a) 0 ha))

@[simp] theorem decodeRoot_join {A : Type u} {Y : Type v} (base : A → Set Y)
    (a : ℕ → Syntax A) (ha : ∀ i, rawValid (a i)) :
    decodeRoot base (join a) (raw_valid_join ha) = ⋃ i, decodeRoot base (a i) (ha i) := by
  exact (decodeAt_join base (show Acc (treeStep (join a)) [] from raw_valid_join ha) rfl).trans
    (iUnion_congr fun i => decode_cut base (join a) i (ha i))

theorem decodeRoot_congr {A : Type u} {Y : Type v} (base : A → Set Y) {a b : Syntax A}
    (h : a=b) (ha : rawValid a) (hb : rawValid b) :
    decodeRoot base a ha = decodeRoot base b hb := by subst b; rfl

@[simp] theorem decodeRoot_either {A : Type u} {Y : Type v} (base : A → Set Y)
    (a b : Syntax A) (ha : rawValid a) (hb : rawValid b) :
    decodeRoot base (either a b) (raw_valid_either ha hb) =
      decodeRoot base a ha ∪ decodeRoot base b hb := by
  have h (i : ℕ) : rawValid (if i=0 then a else b) := by by_cases hi : i=0 <;> simp [hi,ha,hb]
  change decodeRoot base (join (fun i => if i=0 then a else b)) (raw_valid_join h) = _
  rw [decodeRoot_join base _ h]
  have hz : decodeRoot base (if (0:ℕ)=0 then a else b) (h 0) = decodeRoot base a ha :=
    decodeRoot_congr base (ite_eq_left rfl) _ _
  have hb' (i : ℕ) (hi : i≠0) :
      decodeRoot base (if i=0 then a else b) (h i) = decodeRoot base b hb :=
    decodeRoot_congr base (ite_eq_right hi) _ _
  ext y
  simp only [mem_iUnion,mem_union]
  constructor
  · rintro ⟨i,hi⟩
    by_cases h0 : i=0
    · subst i
      rw [hz] at hi
      exact Or.inl hi
    · rw [hb' i h0] at hi
      exact Or.inr hi
  · rintro (hya | hyb)
    · exact ⟨0,hz.symm ▸ hya⟩
    · exact ⟨1,(hb' 1 Nat.one_ne_zero).symm ▸ hyb⟩

@[simp] theorem decodeRoot_both {A : Type u} {Y : Type v} (base : A → Set Y)
    (a b : Syntax A) (ha : rawValid a) (hb : rawValid b) :
    decodeRoot base (both a b) (raw_valid_both ha hb) =
      decodeRoot base a ha ∩ decodeRoot base b hb := by
  change decodeRoot base (negate (either (negate a) (negate b)))
    (raw_valid_negate (raw_valid_either (raw_valid_negate ha) (raw_valid_negate hb))) = _
  rw [decodeRoot_negate base _ (raw_valid_either (raw_valid_negate ha) (raw_valid_negate hb)),
    decodeRoot_either base _ _ (raw_valid_negate ha) (raw_valid_negate hb),
    decodeRoot_negate base a ha,decodeRoot_negate base b hb,compl_union,compl_compl,compl_compl]

def meetSyntax {A : Type u} (a : ℕ → Syntax A) : Syntax A := negate (join fun i => negate (a i))

theorem raw_valid_meet {A : Type u} {a : ℕ → Syntax A} (ha : ∀ i, rawValid (a i)) :
    rawValid (meetSyntax a) :=
  raw_valid_negate (raw_valid_join (fun i => raw_valid_negate (ha i)))

@[simp] theorem decodeRoot_meet {A : Type u} {Y : Type v} (base : A → Set Y)
    (a : ℕ → Syntax A) (ha : ∀ i, rawValid (a i)) :
    decodeRoot base (meetSyntax a) (raw_valid_meet ha) = ⋂ i, decodeRoot base (a i) (ha i) := by
  change decodeRoot base (negate (join fun i => negate (a i)))
    (raw_valid_negate (raw_valid_join fun i => raw_valid_negate (ha i))) = _
  rw [decodeRoot_negate base _ (raw_valid_join fun i => raw_valid_negate (ha i)),
    decodeRoot_join base _ (fun i => raw_valid_negate (ha i)),compl_iUnion]
  exact iInter_congr fun i => (congrArg (fun S : Set Y => Sᶜ)
    (decodeRoot_negate base (a i) (ha i))).trans (compl_compl _)

#print axioms raw_valid_meet
#print axioms decodeRoot_both
#print axioms decodeRoot_meet
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictPairedCompilerStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.PairedSeparator
open Set Function MeasureTheory
open scoped Classical

inductive SepAtom where
  | empty
  | full
  | digit (index value : ℕ)
  deriving DecidableEq

instance : TopologicalSpace SepAtom := ⊥
instance : DiscreteTopology SepAtom := ⟨rfl⟩

def sepBasic : SepAtom → Set Baire
  | .empty => ∅
  | .full => univ
  | .digit m i => {x | x m = i}

def guardAll {A : Type*} (a : Syntax A) (b : ℕ → Syntax A) : Syntax A :=
  negate (join fun n => if n=0 then negate a else negate (b (n-1)))

theorem guardAll_branch_valid {A : Type*} {a : Syntax A} {b : ℕ → Syntax A}
    (ha : rawValid a) (hb : ∀ i, rawValid (b i)) (n : ℕ) :
    rawValid (if n=0 then negate a else negate (b (n-1))) := by
  by_cases hn : n=0
  · rw [ite_eq_left hn]; exact raw_valid_negate ha
  · rw [ite_eq_right hn]; exact raw_valid_negate (hb _)

theorem raw_valid_guardAll {A : Type*} {a : Syntax A} {b : ℕ → Syntax A}
    (ha : rawValid a) (hb : ∀ i, rawValid (b i)) : rawValid (guardAll a b) :=
  raw_valid_negate (raw_valid_join (guardAll_branch_valid ha hb))

theorem decodeRoot_guardAll {A Y : Type*} (base : A → Set Y)
    (a : Syntax A) (b : ℕ → Syntax A) (ha : rawValid a) (hb : ∀ i, rawValid (b i)) :
    decodeRoot base (guardAll a b) (raw_valid_guardAll ha hb) =
      decodeRoot base a ha ∩ ⋂ k, decodeRoot base (b k) (hb k) := by
  let c (n : ℕ) := if n=0 then negate a else negate (b (n-1))
  have hc := guardAll_branch_valid ha hb
  change decodeRoot base (negate (join c)) (raw_valid_negate (raw_valid_join hc)) = _
  rw [decodeRoot_negate base _ (raw_valid_join hc),decodeRoot_join base c hc,compl_iUnion]
  have h0 : decodeRoot base (c 0) (hc 0) = (decodeRoot base a ha)ᶜ :=
    (decodeRoot_congr base (ite_eq_left rfl) _ _).trans (decodeRoot_negate base a ha)
  have hn (k : ℕ) : decodeRoot base (c (k+1)) (hc (k+1)) =
      (decodeRoot base (b k) (hb k))ᶜ := by
    have h : c (k+1) = negate (b k) := by simp [c]
    exact (decodeRoot_congr base h _ _).trans (decodeRoot_negate base (b k) (hb k))
  ext y
  simp only [mem_iInter,mem_compl_iff,mem_inter_iff]
  constructor
  · intro h
    refine ⟨?_,fun k => ?_⟩
    · simpa only [h0,mem_compl_iff,not_not] using h 0
    · simpa only [hn,mem_compl_iff,not_not] using h (k+1)
  · rintro ⟨hy,hys⟩ (_ | k)
    · simpa only [h0,mem_compl_iff,not_not] using hy
    · simpa only [hn,mem_compl_iff,not_not] using hys k

/-- Computes each node tag by reading a finite address. Recursive calls use
a strict suffix of that address; no well-founded rank or set evaluation is an
input. The apparent extra digits correspond to complement unary children;
only the zero children can be followed by a live reading. -/
def compiledTag (T S : Flags) (a : State) (w : List ℕ) : SepAtom ⊕ Bool :=
  if T (a.point,a.left) then
    if S (a.point,a.right) then
      match w with
      | [] => .inr true
      | [_] => .inr true
      | [_,_] => .inr false
      | [_,_,_] => .inr true
      | [_,_,_,_] => .inr false
      | i :: j :: _ :: d :: _ :: tail =>
        if d=0 then .inl (.digit a.point.length i)
        else compiledTag T S (advance a i j (d-1)) tail
    else .inl .full
  else .inl .empty

def compile (T S : Flags) (a : State) : Syntax SepAtom := compiledTag T S a

theorem compile_empty {T S : Flags} {a : State} (h : T (a.point,a.left) ≠ true) :
    compile T S a = leaf .empty := by
  funext w
  rcases w with _ | ⟨i,_ | ⟨j,_ | ⟨o,_ | ⟨d,_ | ⟨p,w⟩⟩⟩⟩⟩ <;>
    simp [compile,compiledTag,h,leaf]

theorem compile_full {T S : Flags} {a : State} (ht : T (a.point,a.left)=true)
    (hs : S (a.point,a.right) ≠ true) : compile T S a = leaf .full := by
  funext w
  rcases w with _ | ⟨i,_ | ⟨j,_ | ⟨o,_ | ⟨d,_ | ⟨p,w⟩⟩⟩⟩⟩ <;>
    simp [compile,compiledTag,ht,hs,leaf]

theorem compile_live {T S : Flags} {a : State} (ht : T (a.point,a.left)=true)
    (hs : S (a.point,a.right)=true) :
    compile T S a = join (fun i => join (fun j => guardAll (leaf (.digit a.point.length i))
      (fun k => compile T S (advance a i j k)))) := by
  funext w
  rcases w with _ | ⟨i,_ | ⟨j,_ | ⟨o,_ | ⟨d,_ | ⟨p,w⟩⟩⟩⟩⟩
  · simp [compile,compiledTag,ht,hs,join]
  · simp [compile,compiledTag,ht,hs,join]
  · simp [compile,compiledTag,ht,hs,join,guardAll,negate]
  · simp [compile,compiledTag,ht,hs,join,guardAll,negate]
  · by_cases hd : d=0 <;> simp [compile,compiledTag,ht,hs,join,guardAll,hd,negate]
  · by_cases hd : d=0
    · simp [compile,compiledTag,ht,hs,join,guardAll,hd,negate,leaf]
    · simp [compile,compiledTag,ht,hs,join,guardAll,hd,negate]

theorem compiled_valid {T S : Flags} {a : State} (h : Acc (Step T S) a) :
    rawValid (compile T S a) := by
  induction h with
  | intro a h ih =>
    by_cases ht : T (a.point,a.left)=true
    · by_cases hs : S (a.point,a.right)=true
      · rw [compile_live ht hs]
        exact raw_valid_join fun i => raw_valid_join fun j =>
          raw_valid_guardAll (raw_valid_leaf _) (fun k => ih _ (advance_step ht hs i j k))
      · rw [compile_full ht hs]; exact raw_valid_leaf _
    · rw [compile_empty ht]; exact raw_valid_leaf _

theorem compiled_eval {T S : Flags} {a : State} (h : Acc (Step T S) a) :
    decodeRoot sepBasic (compile T S a) (compiled_valid h) = separateAt T S a h := by
  induction h with
  | intro a h ih =>
    rw [separateAt_eq]
    split
    · rename_i ht
      split
      · rename_i hs
        let c (i j : ℕ) := guardAll (leaf (.digit a.point.length i))
          (fun k => compile T S (advance a i j k))
        have hc (i j : ℕ) : rawValid (c i j) := raw_valid_guardAll (raw_valid_leaf _)
          (fun k => compiled_valid (h _ (advance_step ht hs i j k)))
        refine (decodeRoot_congr _ (compile_live ht hs) _ (raw_valid_join fun i => raw_valid_join (hc i))).trans ?_
        rw [decodeRoot_join _ _ (fun i => raw_valid_join (hc i))]
        apply iUnion_congr
        intro i
        rw [decodeRoot_join _ _ (hc i)]
        ext y
        simp only [mem_iUnion,mem_inter_iff,mem_iInter]
        constructor
        · rintro ⟨j,hj⟩
          have hJ := decodeRoot_guardAll sepBasic (leaf (.digit a.point.length i))
            (fun k => compile T S (advance a i j k)) (raw_valid_leaf _)
            (fun k => compiled_valid (h _ (advance_step ht hs i j k)))
          change y ∈ decodeRoot sepBasic (c i j) (hc i j) at hj
          rw [show decodeRoot sepBasic (c i j) (hc i j) = _ from hJ,decodeRoot_leaf] at hj
          exact ⟨hj.1,⟨j,fun k => (ih _ (advance_step ht hs i j k)) ▸ mem_iInter.mp hj.2 k⟩⟩
        · rintro ⟨hy,j,hj⟩
          refine ⟨j,?_⟩
          have hJ := decodeRoot_guardAll sepBasic (leaf (.digit a.point.length i))
            (fun k => compile T S (advance a i j k)) (raw_valid_leaf _)
            (fun k => compiled_valid (h _ (advance_step ht hs i j k)))
          change y ∈ decodeRoot sepBasic (c i j) (hc i j)
          rw [show decodeRoot sepBasic (c i j) (hc i j) = _ from hJ,decodeRoot_leaf]
          exact ⟨hy,mem_iInter.mpr fun k => (ih _ (advance_step ht hs i j k)).symm ▸ hj k⟩
      · rename_i hs
        exact (decodeRoot_congr _ (compile_full ht hs) _ (raw_valid_leaf _)).trans (decodeRoot_leaf _ _)
    · rename_i ht
      exact (decodeRoot_congr _ (compile_empty ht) _ (raw_valid_leaf _)).trans (decodeRoot_leaf _ _)

theorem compiled_tree_separator (T S : Flags) (h : Disjoint (Projection T) (Projection S)) :
    ∃ hv : rawValid (compile T S root),
      Projection T ⊆ decodeRoot sepBasic (compile T S root) hv ∧
      Disjoint (Projection S) (decodeRoot sepBasic (compile T S root) hv) := by
  let hRoot := synchronized_root_accessible T S h
  refine ⟨compiled_valid hRoot,?_⟩
  rw [compiled_eval hRoot]
  constructor
  · rintro x ⟨y,hy⟩
    exact separateAt_accepts_left hRoot x y hy 0 rfl rfl
  · rw [Set.disjoint_left]
    rintro x ⟨z,hz⟩
    exact separateAt_rejects_right hRoot x z hz 0 rfl rfl

#print axioms compiled_valid
#print axioms compiled_eval
#print axioms compiled_tree_separator
end InvariantsUniversality.CompactIncompatibility.TreeLower.PairedSeparator


-- exact source: IUCompactConflictNumericPairedSeparatorStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.PairedSeparator
open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology Classical

/-- A fixed, finite query bank for one output tag, independent of the answers
from either flag oracle. At a terminal, it may overread a finite suffix. -/
def queryStates (a : State) : List ℕ → List State
  | i :: j :: _ :: d :: _ :: w =>
    a :: if d=0 then [] else queryStates (advance a i j (d-1)) w
  | _ => [a]

theorem self_mem_queryStates (a : State) (w : List ℕ) : a ∈ queryStates a w := by
  rcases w with _ | ⟨i,_ | ⟨j,_ | ⟨o,_ | ⟨d,_ | ⟨p,w⟩⟩⟩⟩⟩ <;> simp [queryStates]

def AgreesAt (a : State) (p q : Flags × Flags) : Prop :=
  p.1 (a.point,a.left) = q.1 (a.point,a.left) ∧ p.2 (a.point,a.right) = q.2 (a.point,a.right)

theorem compiledTag_eq_of_queries (p q : Flags × Flags) (a : State) :
    ∀ (w : List ℕ), (∀ b ∈ queryStates a w, AgreesAt b p q) →
    compiledTag p.1 p.2 a w = compiledTag q.1 q.2 a w
  | [],h => by
      have hh := h a (self_mem_queryStates a [])
      simp [compiledTag,hh.1,hh.2]
  | [i],h => by
      have hh := h a (self_mem_queryStates a [i])
      simp [compiledTag,hh.1,hh.2]
  | [i,j],h => by
      have hh := h a (self_mem_queryStates a [i,j])
      simp [compiledTag,hh.1,hh.2]
  | [i,j,o],h => by
      have hh := h a (self_mem_queryStates a [i,j,o])
      simp [compiledTag,hh.1,hh.2]
  | [i,j,o,d],h => by
      have hh := h a (self_mem_queryStates a [i,j,o,d])
      simp [compiledTag,hh.1,hh.2]
  | i::j::o::d::t::w,h => by
      have hh := h a (self_mem_queryStates a (i::j::o::d::t::w))
      by_cases hd : d=0
      · simp [compiledTag,hh.1,hh.2,hd]
      · have h' : ∀ b ∈ queryStates (advance a i j (d-1)) w, AgreesAt b p q := by
          intro b hb
          apply h b
          simp [queryStates,hd,hb]
        have hr := compiledTag_eq_of_queries p q (advance a i j (d-1)) w h'
        simp [compiledTag,hh.1,hh.2,hd,hr]
termination_by w => w.length
decreasing_by simp_wf; omega

theorem agreesAt_eventually (a : State) (p : Flags × Flags) :
    ∀ᶠ q in 𝓝 p, AgreesAt a p q := by
  have hT : Continuous (fun q : Flags × Flags => q.1 (a.point,a.left)) :=
    (continuous_apply _).comp continuous_fst
  have hS : Continuous (fun q : Flags × Flags => q.2 (a.point,a.right)) :=
    (continuous_apply _).comp continuous_snd
  have hL := (isOpen_discrete ({p.1 (a.point,a.left)} : Set Bool)).preimage hT
  have hR := (isOpen_discrete ({p.2 (a.point,a.right)} : Set Bool)).preimage hS
  have hL' := hL.mem_nhds (show p.1 (a.point,a.left) ∈ ({p.1 (a.point,a.left)} : Set Bool) from rfl)
  have hR' := hR.mem_nhds (show p.2 (a.point,a.right) ∈ ({p.2 (a.point,a.right)} : Set Bool) from rfl)
  filter_upwards [hL',hR'] with q hq hr
  exact ⟨(show q.1 (a.point,a.left) = _ from hq).symm,(show q.2 (a.point,a.right) = _ from hr).symm⟩

theorem agreesFinite_eventually (L : List State) (p : Flags × Flags) :
    ∀ᶠ q in 𝓝 p, ∀ a ∈ L, AgreesAt a p q := by
  induction L with
  | nil => exact Eventually.of_forall (by simp)
  | cons a L ih =>
    filter_upwards [agreesAt_eventually a p,ih] with q h0 h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h0
    · exact h b hb

theorem compile_continuous (a : State) : Continuous (fun p : Flags × Flags => compile p.1 p.2 a) := by
  apply continuous_pi
  intro w
  apply continuous_iff_continuousAt.mpr
  intro p
  refine tendsto_const_nhds.congr' ?_
  exact (agreesFinite_eventually (queryStates a w) p).mono
    (fun q h => compiledTag_eq_of_queries p q a w h)

def sepEncode : SepAtom ⊕ Bool → ℕ
  | .inr false => 0
  | .inr true => 1
  | .inl .empty => 2
  | .inl .full => 3
  | .inl (.digit m i) => 4 + Nat.pair m i

def sepDecode : ℕ → SepAtom ⊕ Bool
  | 0 => .inr false
  | 1 => .inr true
  | 2 => .inl .empty
  | 3 => .inl .full
  | n+4 => .inl (.digit (Nat.unpair n).1 (Nat.unpair n).2)

theorem sepDecode_encode (x : SepAtom ⊕ Bool) : sepDecode (sepEncode x) = x := by
  rcases x with (_ | _ | ⟨m,i⟩) | (_ | _)
  all_goals try rfl
  simp [sepEncode, Nat.add_comm 4, sepDecode]

def numericSeparator (p : Flags × Flags) : NatSyntax :=
  fun j => sepEncode (compile p.1 p.2 root (wordAt j))

theorem numericSeparator_continuous : Continuous numericSeparator := by
  apply continuous_pi
  intro j
  have hc (w : List ℕ) : Continuous (fun p : Flags × Flags => compile p.1 p.2 root w) :=
    (continuous_apply w).comp (compile_continuous root)
  exact (continuous_of_discreteTopology : Continuous sepEncode).comp (hc (wordAt j))

theorem numericSeparator_exact (p : Flags × Flags) :
    interpretTags sepDecode (numericSeparator p) = compile p.1 p.2 root := by
  funext w
  simp [interpretTags,numericSeparator,sepDecode_encode,wordAt]

/-- Exact total real-to-code compiler. The output is well-founded on all
disjoint pairs, and both infinite tree projections are separated by its
unbounded raw Boolean evaluation. No additional real chooses a rank. -/
theorem numericSeparates_disjoint (p : Flags × Flags)
    (h : Disjoint (Projection p.1) (Projection p.2)) :
    ∃ hv : rawValid (interpretTags sepDecode (numericSeparator p)),
      Projection p.1 ⊆ decodeRoot sepBasic (interpretTags sepDecode (numericSeparator p)) hv ∧
      Disjoint (Projection p.2) (decodeRoot sepBasic (interpretTags sepDecode (numericSeparator p)) hv) := by
  rw [numericSeparator_exact]
  exact compiled_tree_separator _ _ h

#print axioms numericSeparator_continuous
#print axioms numericSeparates_disjoint
end InvariantsUniversality.CompactIncompatibility.TreeLower.PairedSeparator


-- exact source: IUCompactConflictOracleBankStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleRegister
open Set Function Filter MeasureTheory
open scoped Topology Classical

inductive Instr where
  | halt (r : ℕ)
  | zero (r next : ℕ)
  | succ (r next : ℕ)
  | pred (r zeroTarget positiveTarget : ℕ)
  | copy (dst src next : ℕ)
  | query (dst index next : ℕ)

def instructionCode : Instr → List ℕ
  | .halt r => [0,r]
  | .zero r t => [1,r,t]
  | .succ r t => [2,r,t]
  | .pred r z t => [3,r,z,t]
  | .copy d r t => [4,d,r,t]
  | .query d r t => [5,d,r,t]

instance : Countable Instr := (show Injective instructionCode by
  intro a b h
  cases a <;> cases b <;> simp_all [instructionCode]).countable

abbrev Program := List Instr
abbrev Regs := ℕ → ℕ
/-- The last component is zero while running and is answer + 1 if halted. -/
abbrev State := ℕ × Regs × ℕ
abbrev Point := Baire × State

def put (r v : ℕ) (a : Regs) : Regs := fun i => if i = r then v else a i

def stepInstr (p : Baire) (s : State) : Instr → State
  | .halt r => (s.1,s.2.1,s.2.1 r + 1)
  | .zero r t => (t,put r 0 s.2.1,0)
  | .succ r t => (t,put r (s.2.1 r+1) s.2.1,0)
  | .pred r z t => if s.2.1 r=0 then (z,s.2.1,0) else (t,put r (s.2.1 r-1) s.2.1,0)
  | .copy d r t => (t,put d (s.2.1 r) s.2.1,0)
  | .query d r t => (t,put d (p (s.2.1 r)) s.2.1,0)

def step (M : Program) (p : Baire) (s : State) : State :=
  if s.2.2 = 0 then stepInstr p s (M[s.1]?.getD (.halt 0)) else s

def start (j : ℕ) : State := (0,put 0 j (fun _ => 0),0)

def run (M : Program) (p : Baire) (j : ℕ) : ℕ → State
  | 0 => start j
  | t+1 => step M p (run M p j t)

def answer (M : Program) (p : Baire) (j t : ℕ) : ℕ := (run M p j t).2.2

theorem continuous_discrete_dispatch {Z Y I : Type*}
    [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace I] [DiscreteTopology I]
    {k : Z → I} (hk : Continuous k) {f : I → Z → Y} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun z => f (k z) z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hNear : ∀ᶠ w in 𝓝 z, k w = k z :=
    hk.continuousAt ((isOpen_discrete {k z}).mem_nhds (mem_singleton _))
  exact ((hf (k z)).continuousAt.tendsto).congr' (hNear.mono fun w hw => by change f (k z) w = f (k w) w; rw [hw])

theorem put_continuous {Z : Type*} [TopologicalSpace Z]
    (r : ℕ) {v : Z → ℕ} (hv : Continuous v) {a : Z → Regs} (ha : Continuous a) :
    Continuous (fun z => put r (v z) (a z)) := by
  apply continuous_pi
  intro i
  by_cases h : i=r
  · simpa only [put,ite_eq_left h] using hv
  · simpa only [put,ite_eq_right h,Function.comp_def] using (continuous_apply i).comp ha

theorem stepInstr_continuous (i : Instr) :
    Continuous (fun q : Point => stepInstr q.1 q.2 i) := by
  have r (i : ℕ) : Continuous (fun q : Point => q.2.2.1 i) :=
    (continuous_apply i).comp continuous_snd.snd.fst
  have rm : Continuous (fun q : Point => q.2.2.1) := continuous_snd.snd.fst
  have succ (i : ℕ) : Continuous (fun q : Point => q.2.2.1 i+1) :=
    (continuous_of_discreteTopology (f := fun j : ℕ => j+1)).comp (r i)
  have pred (i : ℕ) : Continuous (fun q : Point => q.2.2.1 i-1) :=
    (continuous_of_discreteTopology (f := fun j : ℕ => j-1)).comp (r i)
  cases i with
  | halt i => exact continuous_snd.fst.prodMk (rm.prodMk (succ i))
  | zero i t => exact continuous_const.prodMk ((put_continuous i continuous_const rm).prodMk continuous_const)
  | succ i t => exact continuous_const.prodMk ((put_continuous i (succ i) rm).prodMk continuous_const)
  | pred i z t =>
    refine continuous_discrete_dispatch (r i) (f := fun (k : ℕ) (q : Point) =>
      if k=0 then (z,q.2.2.1,0) else (t,put i (q.2.2.1 i-1) q.2.2.1,0)) ?_
    intro k
    by_cases h : k = 0
    · simpa only [ite_eq_left h] using continuous_const.prodMk (rm.prodMk continuous_const)
    · simpa only [ite_eq_right h] using
        continuous_const.prodMk ((put_continuous i (pred i) rm).prodMk continuous_const)
  | copy d i t => exact continuous_const.prodMk ((put_continuous d (r i) rm).prodMk continuous_const)
  | query d i t =>
    have hQuery : Continuous (fun q : Point => q.1 (q.2.2.1 i)) :=
      continuous_discrete_dispatch (r i) (fun j => (continuous_apply j).comp continuous_fst)
    exact continuous_const.prodMk ((put_continuous d hQuery rm).prodMk continuous_const)

theorem step_continuous (M : Program) : Continuous (fun q : Point => step M q.1 q.2) := by
  have hP : Continuous (fun q : Point => stepInstr q.1 q.2 (M[q.2.1]?.getD (.halt 0))) :=
    continuous_discrete_dispatch continuous_snd.fst (fun j => stepInstr_continuous (M[j]?.getD (.halt 0)))
  refine continuous_discrete_dispatch continuous_snd.snd.snd (f := fun k (q : Point) =>
    if k=0 then stepInstr q.1 q.2 (M[q.2.1]?.getD (.halt 0)) else q.2) ?_
  intro k
  by_cases h : k=0
  · simpa only [ite_eq_left h] using hP
  · simpa only [ite_eq_right h] using continuous_snd

theorem run_continuous (M : Program) (j t : ℕ) :
    Continuous (fun p : Baire => run M p j t) := by
  induction t with
  | zero => exact continuous_const
  | succ t ih => exact (step_continuous M).comp (continuous_id.prodMk ih)

theorem answer_continuous (M : Program) (j t : ℕ) :
    Continuous (fun p : Baire => answer M p j t) :=
  continuous_snd.snd.comp (run_continuous M j t)

theorem step_of_halted (M : Program) (p : Baire) (s : State) (hs : s.2.2 ≠ 0) :
    step M p s = s := by simp [step,hs]

theorem halt_stable (M : Program) (p : Baire) (j : ℕ) {t m : ℕ} (ht : answer M p j t ≠ 0)
    (hm : t ≤ m) : run M p j m = run M p j t := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    change step M p (run M p j m) = _
    rw [ih,step_of_halted M p _ ht]

theorem unique_halt_answer (M : Program) (p : Baire) (j : ℕ) {t m : ℕ}
    (ht : answer M p j t ≠ 0) (hm : answer M p j m ≠ 0) :
    answer M p j t = answer M p j m := by
  rcases le_total t m with h | h
  · exact (congrArg (fun s : State => s.2.2) (halt_stable M p j ht h)).symm
  · exact congrArg (fun s : State => s.2.2) (halt_stable M p j hm h)

def Halts (M : Program) (p : Baire) (j : ℕ) : Prop :=
  ∃ t, answer M p j t ≠ 0

def Total (M : Program) (p : Baire) : Prop := ∀ j, Halts M p j

noncomputable def readOutput (M : Program) (p : Baire) (j : ℕ) : ℕ :=
  if h : Halts M p j then answer M p j (Nat.find h) - 1 else 0

theorem halts_borel (M : Program) (j : ℕ) : MeasurableSet {p | Halts M p j} := by
  rw [show {p | Halts M p j} = ⋃ t, {p | answer M p j t ≠ 0} by ext p; simp [Halts]]
  exact MeasurableSet.iUnion fun t => ((answer_continuous M j t).measurable (measurableSet_singleton 0)).compl

theorem total_borel (M : Program) : MeasurableSet {p | Total M p} := by
  rw [show {p | Total M p} = ⋂ j, {p | Halts M p j} by ext p; simp [Total]]
  exact MeasurableSet.iInter (halts_borel M)

theorem readOutput_spec (M : Program) (p : Baire) (j o : ℕ) :
    readOutput M p j = o ↔ (∃ t, answer M p j t = o+1) ∨ ¬ Halts M p j ∧ o = 0 := by
  by_cases h : Halts M p j
  · have hh := Nat.find_spec h
    rw [readOutput,dite_eq_left h]
    constructor
    · intro e
      exact Or.inl ⟨Nat.find h,by omega⟩
    · rintro (⟨t,ht⟩ | ⟨hn,_⟩)
      · have he := unique_halt_answer M p j hh (show answer M p j t ≠ 0 by simp [ht])
        omega
      · exact False.elim (hn h)
  · rw [readOutput,dite_eq_right h]
    constructor
    · intro e
      exact Or.inr ⟨h,e.symm⟩
    · rintro (⟨t,ht⟩ | ⟨_,ho⟩)
      · exact False.elim (h ⟨t,by simp [ht]⟩)
      · exact ho.symm

theorem readOutput_borel (M : Program) (j : ℕ) :
    Measurable (fun p => readOutput M p j) := by
  apply measurable_to_countable'
  intro o
  have he : {p | readOutput M p j = o} =
      (⋃ t, {p | answer M p j t = o+1}) ∪ ({p | Halts M p j}ᶜ ∩ {_p : Baire | o=0}) := by
    ext p
    simp [readOutput_spec]
  change MeasurableSet {p | readOutput M p j = o}
  rw [he]
  exact (MeasurableSet.iUnion fun t =>
    (answer_continuous M j t).measurable (measurableSet_singleton (o+1))).union
      ((halts_borel M j).compl.inter (MeasurableSet.const _))

/-- A partial oracle program never masquerades as a total syntax code.
Its output is the nominated invalid fallback unless it halts at all entries. -/
noncomputable def code (fallback : NatSyntax) (M : Program) (p : Baire) : NatSyntax :=
  if Total M p then readOutput M p else fallback

theorem code_borel (fallback : NatSyntax) (M : Program) :
    Measurable (code fallback M) := by
  exact Measurable.ite (total_borel M) (measurable_pi_iff.mpr (readOutput_borel M)) measurable_const

theorem program_bank_exists (fallback : NatSyntax) :
    ∃ b : ℕ → Baire → NatSyntax, (∀ i, Measurable (b i)) ∧
      ∀ M : Program, ∃ i, b i = code fallback M := by
  obtain ⟨M,hM⟩ := exists_surjective_nat Program
  exact ⟨fun i => code fallback (M i),fun i => code_borel fallback (M i),fun m => by
    obtain ⟨i,rfl⟩ := hM m
    exact ⟨i,rfl⟩⟩

#print axioms program_bank_exists
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleRegister


-- exact source: IUCompactConflictPackedBankStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory
open scoped Classical

def packOracle (p : PairCode × Baire) : Baire := fun n =>
  let (i,j) := Nat.unpair n
  if i=0 then p.1.1 j else if i=1 then p.1.2 j else p.2 j

theorem packOracle_continuous : Continuous packOracle := by
  apply continuous_pi
  intro n
  simp only [packOracle]
  rcases Nat.unpair n with ⟨i,j⟩
  change Continuous (fun a : PairCode × Baire => if i=0 then a.1.1 j
     else if i=1 then a.1.2 j else a.2 j)
  by_cases hi : i=0
  · simpa only [ite_eq_left hi,Function.comp_def] using
      ((continuous_apply j).comp continuous_fst.fst :
        Continuous (fun a : PairCode × Baire => a.1.1 j))
  · by_cases hi' : i=1
    · simpa only [ite_eq_right hi,ite_eq_left hi',Function.comp_def] using
        ((continuous_apply j).comp continuous_fst.snd :
          Continuous (fun a : PairCode × Baire => a.1.2 j))
    · simpa only [ite_eq_right hi,ite_eq_right hi',Function.comp_def] using
        ((continuous_apply j).comp continuous_snd :
          Continuous (fun a : PairCode × Baire => a.2 j))

@[simp] theorem packOracle_first (p : PairCode × Baire) (j : ℕ) :
    packOracle p (Nat.pair 0 j) = p.1.1 j := by simp [packOracle]

@[simp] theorem packOracle_second (p : PairCode × Baire) (j : ℕ) :
    packOracle p (Nat.pair 1 j) = p.1.2 j := by simp [packOracle]

@[simp] theorem packOracle_point (p : PairCode × Baire) (j : ℕ) :
    packOracle p (Nat.pair 2 j) = p.2 j := by simp [packOracle]

def loopingFallback : NatSyntax := fun _ => 1

theorem loopingFallback_invalid {A : Type u} (tag : ℕ → A ⊕ Bool) (h : tag 1 = Sum.inr true) :
    ¬ rawValid (interpretTags tag loopingFallback) := by
  rw [rawValid_iff_no_chain]
  push Not
  refine ⟨fun n => List.replicate n 0,rfl,?_⟩
  intro n
  exact ⟨0,by simp [List.replicate_add],Or.inl h⟩

/-- The literal outer pair and inner Baire point form the only oracle.
Every program appears in one fixed Borel numerical bank. Any partial
program receives the actually ill-founded fallback rather than a fabricated
valid empty-column reader. No completeness for Δ¹₁ is claimed. -/
theorem packed_program_bank :
    ∃ bank : ℕ → (PairCode × Baire) → NatSyntax,
      (∀ i, Measurable (bank i)) ∧
      ∀ M : OracleRegister.Program, ∃ n,
        ∀ p, bank n p = OracleRegister.code loopingFallback M (packOracle p) := by
  obtain ⟨bank,hB,hAll⟩ := OracleRegister.program_bank_exists loopingFallback
  refine ⟨fun n => bank n ∘ packOracle,fun n => (hB n).comp packOracle_continuous.measurable,?_⟩
  intro M
  obtain ⟨n,hn⟩ := hAll M
  refine ⟨n,fun p => ?_⟩
  exact congrFun hn (packOracle p)

#print axioms packed_program_bank
#print axioms loopingFallback_invalid
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictSignedOracleBankStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.PairedSeparator
open Set Function MeasureTheory
open scoped Classical

def flagsOfStream (r : Baire) : Flags :=
  fun w => decide (r (Encodable.encode w) ≠ 0)

theorem flagsOfStream_continuous : Continuous flagsOfStream := by
  apply continuous_pi
  intro w
  exact (continuous_of_discreteTopology : Continuous (fun n : ℕ => decide (n≠0))).comp
    (continuous_apply (Encodable.encode w))

noncomputable def oracleFlags (M : OracleRegister.Program) (p : Baire) : Flags :=
  flagsOfStream (OracleRegister.readOutput M p)

/-- The verified same-parameter bridge from two literal total oracle tree
presentations to a single index in a fixed Borel raw-code bank. The bank
does not need to decide whether the two projected sets are complementary.
Agreement is checked only for an actual signed presentation. -/
theorem signed_oracle_bank :
    ∃ bank : ℕ → Baire → NatSyntax, (∀ n, Measurable (bank n)) ∧
      ∀ (M N : OracleRegister.Program), ∃ n, ∀ (p : Baire)
        (_ : OracleRegister.Total M p) (_ : OracleRegister.Total N p),
        Projection (oracleFlags N p) = (Projection (oracleFlags M p))ᶜ →
        ∃ hv : rawValid (interpretTags sepDecode (bank n p)),
          decodeRoot sepBasic (interpretTags sepDecode (bank n p)) hv = Projection (oracleFlags M p) := by
  let fallback : NatSyntax := fun _ => 0
  obtain ⟨b,hb,hAll⟩ := OracleRegister.program_bank_exists fallback
  let F (n : ℕ) (p : Baire) : Flags × Flags :=
    (flagsOfStream (b (Nat.unpair n).1 p),flagsOfStream (b (Nat.unpair n).2 p))
  let bank (n : ℕ) : Baire → NatSyntax := numericSeparator ∘ F n
  have hF (n : ℕ) : Measurable (F n) :=
    (flagsOfStream_continuous.measurable.comp (hb _)).prodMk
      (flagsOfStream_continuous.measurable.comp (hb _))
  refine ⟨bank,fun n => numericSeparator_continuous.measurable.comp (hF n),?_⟩
  intro M N
  obtain ⟨i,hi⟩ := hAll M
  obtain ⟨j,hj⟩ := hAll N
  let n := Nat.pair i j
  refine ⟨n,?_⟩
  intro p hM hN hC
  have hEq : F n p = (oracleFlags M p,oracleFlags N p) := by
    simp [F,n,hi,hj,OracleRegister.code,hM,hN,oracleFlags]
  have hd : Disjoint (Projection (oracleFlags M p)) (Projection (oracleFlags N p)) := by
    rw [hC]
    exact disjoint_compl_right
  obtain ⟨hv,hsub,hdis⟩ := numericSeparates_disjoint (oracleFlags M p,oracleFlags N p) hd
  have hEqCode : bank n p = numericSeparator (oracleFlags M p,oracleFlags N p) :=
    congrArg numericSeparator hEq
  rw [hEqCode]
  refine ⟨hv,hsub.antisymm ?_ |>.symm⟩
  intro x hx
  by_contra h
  exact (Set.disjoint_left.mp hdis) (hC.symm ▸ h) hx

#print axioms signed_oracle_bank
end InvariantsUniversality.CompactIncompatibility.TreeLower.PairedSeparator


-- exact source: IUCompactConflictCoreStock

namespace InvariantsUniversality.CompactIncompatibility
open Set Function MeasureTheory MeasurableSpace TopologicalSpace
open scoped Topology
open InvariantsUniversality.HKLColoring
open InvariantsUniversality.Transport.AnalyticQuota


def field {X : Type u} {Y : Type v} [TopologicalSpace Y]
    (K : ℕ → X → Compacts Y) (x : X) : Set Y := ⋃ n, (K n x : Set Y)

def conflict {X : Type u} {Y : Type v} [TopologicalSpace Y]
    (E : Setoid X) (K : ℕ → X → Compacts Y) : Set (ℕ → X) :=
  {s | ∀ n, ∃ (m : ℕ) (j : Fin (m+1) → ℕ),
    (∀ i, E (s (j 0)) (s (j i))) ∧ ¬ (⋂ i, (K n (s (j i)) : Set Y)).Nonempty}

def HasStrictChoice {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace Y]
    (E : Setoid X) (K : ℕ → X → Compacts Y) : Prop :=
  ∃ g : X → Y, Measurable g ∧ (∀ x y, E x y → g x = g y) ∧
    ∀ x, g x ∈ field K x

def BorelColorable {X : Type u} [MeasurableSpace X] (H : Set (ℕ → X)) : Prop :=
  ∃ c : X → ℕ, Measurable c ∧ ∀ s ∈ H, ¬ ∃ i, ∀ j, c (s j) = i

theorem compact_incidence_closed {Y : Type v} [TopologicalSpace Y] [T2Space Y] :
    IsClosed {p : Y × Compacts Y | p.1 ∈ (p.2 : Set Y)} := by
  let f : Y × Compacts Y → Compacts Y × Compacts Y := fun p => ({p.1}, p.2)
  have hf : Continuous f :=
    (Compacts.continuous_singleton.comp continuous_fst).prodMk continuous_snd
  have h := (Compacts.isOpen_setOfPred_disjoint_coe.preimage hf).isClosed_compl
  convert h using 1
  ext ⟨x,K⟩
  simp [f, Set.disjoint_left]

theorem finite_intersection_hit_closed {Y : Type v} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] (m : ℕ) :
    IsClosed {V : Fin m → Compacts Y | (⋂ i, (V i : Set Y)).Nonempty} := by
  let A : Set (Y × (Fin m → Compacts Y)) :=
    ⋂ i : Fin m, (fun p : Y × (Fin m → Compacts Y) => (p.1,p.2 i)) ⁻¹'
      {q : Y × Compacts Y | q.1 ∈ (q.2 : Set Y)}
  have hA : IsClosed A := isClosed_iInter fun i =>
    compact_incidence_closed.preimage
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  convert isClosedMap_snd_of_compactSpace A hA using 1
  ext V
  simp [A, Set.Nonempty]

theorem fieldGraph_measurable {X : Type u} {Y : Type v} [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] (K : ℕ → X → Compacts Y)
    (hK : ∀ n, @Measurable X (Compacts Y) _ (borel _) (K n)) :
    MeasurableSet {p : X × Y | p.2 ∈ field K p.1} := by
  let : MeasurableSpace (Compacts Y) := borel _
  let : BorelSpace (Compacts Y) := ⟨rfl⟩
  rw [show {p : X × Y | p.2 ∈ field K p.1} =
    ⋃ n, {p : X × Y | p.2 ∈ (K n p.1 : Set Y)} by ext p; simp [field]]
  exact MeasurableSet.iUnion fun n =>
    (measurable_snd.prodMk ((hK n).comp measurable_fst)) compact_incidence_closed.measurableSet

theorem same_color_good_column {X : Type u} {Y : Type v} [TopologicalSpace Y] [Nonempty Y]
    {E : Setoid X} {K : ℕ → X → Compacts Y} {c : X → ℕ}
    (hc : ∀ s ∈ conflict E K, ¬ ∃ i, ∀ j, c (s j) = i) (a : ℕ) :
    ∃ n, ∀ (x : X) (m : ℕ) (u : Fin m → X),
      (∀ i, E x (u i) ∧ c (u i) = a) → (⋂ i, (K n (u i) : Set Y)).Nonempty := by
  classical
  by_contra! h
  choose x m u hu hmiss using h
  have hm (n : ℕ) : 0 < m n := by
    by_contra hn
    have e : m n = 0 := Nat.eq_zero_of_not_pos hn
    have he : (⋂ i, (K n (u n i) : Set Y)) = univ := by
      ext y
      simp [e]
    have h : (univ : Set Y) = ∅ := he.symm.trans (hmiss n)
    exact univ_nonempty.ne_empty h
  let : Nonempty (Σ n, Fin (m n)) := ⟨⟨0,0,hm 0⟩⟩
  obtain ⟨d,hd⟩ := exists_surjective_nat (Σ n, Fin (m n))
  let s (i : ℕ) := u (d i).1 (d i).2
  have hMono : ∀ j, c (s j) = a := fun j => (hu (d j).1 (d j).2).2
  have hed : s ∈ conflict E K := by
    intro n
    let eq : Fin ((m n - 1)+1) ≃ Fin (m n) := finCongr (by have hn := hm n; omega)
    have hrep (i : Fin ((m n - 1)+1)) : ∃ j, d j = ⟨n,eq i⟩ := hd _
    choose j hj using hrep
    have hs (i : Fin ((m n - 1)+1)) : s (j i) = u n (eq i) := by
      unfold s
      rw [hj i]
    refine ⟨m n-1,j,fun i => ?_,?_⟩
    · rw [hs,hs]
      exact E.trans (E.symm (hu n (eq 0)).1) (hu n (eq i)).1
    · intro he
      apply (Set.not_nonempty_iff_eq_empty.mpr (hmiss n))
      obtain ⟨y,hy⟩ := he
      exact ⟨y,mem_iInter.mpr fun i => by
        have h := mem_iInter.mp hy (eq.symm i)
        simpa only [hs,Equiv.apply_symm_apply] using h⟩
  exact hc s hed ⟨a,hMono⟩

end InvariantsUniversality.CompactIncompatibility


-- exact source: IUCompactConflictFiniteReflectionStock

namespace InvariantsUniversality.CompactIncompatibility
open Set Function MeasureTheory MeasurableSpace TopologicalSpace
open scoped Classical


def Independent {X : Type u} (H : Set (ℕ → X)) (A : Set X) : Prop :=
  ∀ s ∈ H, ¬ ∀ i, s i ∈ A

section
variable {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

theorem analytic_inter {Z : Type*} [TopologicalSpace Z] [T2Space Z] {A B : Set Z}
    (ha : AnalyticSet A) (hb : AnalyticSet B) : AnalyticSet (A ∩ B) := by
  let D : Bool → Set Z := fun b => if b then A else B
  have hd (b : Bool) : AnalyticSet (D b) := by cases b <;> simp [D,ha,hb]
  convert AnalyticSet.iInter hd using 1
  ext z
  simp [D, Bool.forall_bool, and_comm]

omit [MeasurableSpace X] [BorelSpace X] in
theorem analytic_coordinates {J : Type*} [Nonempty J] [Countable J] {A : Set X}
    (hA : AnalyticSet A) : AnalyticSet {a : J → X | ∀ j, a j ∈ A} := by
  rw [show {a : J → X | ∀ j, a j ∈ A} = ⋂ j : J, (fun a => a j) ⁻¹' A by aesop]
  exact AnalyticSet.iInter fun j => hA.preimage (continuous_apply j)

omit [PolishSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem continuous_fin_cons (n : ℕ) :
    Continuous (fun p : X × (Fin n → X) => @Fin.cons n (fun _ => X) p.1 p.2) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using (continuous_fst : Continuous (Prod.fst : X × (Fin n → X) → X))
  · simpa only [Fin.cons_succ,Function.comp_def] using ((continuous_apply j).comp continuous_snd :
      Continuous (fun p : X × (Fin n → X) => p.2 j))

/-- Ordinary separation for finite restrictions; neither effective
reflection nor a theorem concerning arbitrary countable hyperedges is used. -/
theorem finite_analytic_avoidance (A : Set X) (hA : AnalyticSet A) :
    ∀ (n : ℕ) (R : Set (Fin n → X)), AnalyticSet R →
      (∀ a ∈ R, ¬ ∀ i, a i ∈ A) →
      ∃ C : Set X, MeasurableSet C ∧ A ⊆ C ∧ ∀ a ∈ R, ¬ ∀ i, a i ∈ C := by
  intro n
  induction n with
  | zero =>
    intro R _ hR
    exact ⟨univ,MeasurableSet.univ,subset_univ _,fun a ha _ => hR a ha (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    intro R hRa hR
    let F (p : X × (Fin n → X)) := @Fin.cons n (fun _ => X) p.1 p.2
    have hF : Continuous F := continuous_fin_cons n
    have hD : AnalyticSet {p : X × (Fin n → X) | ∀ j, p.2 j ∈ A} := by
      cases n with
      | zero =>
        convert (isClosed_univ : IsClosed (univ : Set (X × (Fin 0 → X)))).analyticSet using 1
        ext p
        simp
      | succ m => exact (analytic_coordinates (J:=Fin (m+1)) hA).preimage continuous_snd
    let D := Prod.fst '' ((F ⁻¹' R) ∩ {p | ∀ j, p.2 j ∈ A})
    have hDa : AnalyticSet D :=
      (analytic_inter (hRa.preimage hF) hD).image_of_continuous continuous_fst
    have hAD : Disjoint A D := by
      rw [Set.disjoint_left]
      rintro x hx ⟨p,⟨hp,hAp⟩,rfl⟩
      apply hR _ hp
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [F] using hx
      · simpa [F] using hAp j
    obtain ⟨B,hAB,hDB,hBm⟩ := hA.measurablySeparable hDa hAD
    let R' := Prod.snd '' ((F ⁻¹' R) ∩ (Prod.fst ⁻¹' B))
    have hR'a : AnalyticSet R' :=
      (analytic_inter (hRa.preimage hF) (hBm.analyticSet.preimage continuous_fst)).image_of_continuous continuous_snd
    have hR' : ∀ a ∈ R', ¬ ∀ i, a i ∈ A := by
      rintro a ⟨p,⟨hp,hBp⟩,rfl⟩ hAp
      exact (Set.disjoint_left.mp hDB) ⟨p,⟨hp,hAp⟩,rfl⟩ hBp
    obtain ⟨C,hCm,hAC,hC⟩ := ih R' hR'a hR'
    refine ⟨B∩C,hBm.inter hCm,fun x hx => ⟨hAB hx,hAC hx⟩,?_⟩
    intro a ha hab
    let p : X × (Fin n → X) := (a 0,Fin.tail a)
    have hpa : F p = a := Fin.cons_self_tail a
    have hp : p ∈ F ⁻¹' R := by change F p ∈ R; exact hpa.symm ▸ ha
    exact hC p.2 ⟨p,⟨hp,(hab 0).1⟩,rfl⟩ (fun i => (hab i.succ).2)

end

section
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [SecondCountableTopology Y] [Nonempty Y]

theorem analytic_independent_borel_hull (E : Setoid X) (K : ℕ → X → Compacts Y)
    (hE : MeasurableSet {p : X × X | E p.1 p.2})
    (hK : ∀ n, @Measurable X (Compacts Y) _ (borel _) (K n))
    (A : Set X) (hA : AnalyticSet A) (hI : Independent (conflict E K) A) :
    ∃ B : Set X, MeasurableSet B ∧ A ⊆ B ∧ Independent (conflict E K) B := by
  let EA : Setoid A := Setoid.comap Subtype.val E
  let KA (n : ℕ) (x : A) := K n x
  have hn : ∀ s ∈ conflict EA KA, ¬ ∃ i : ℕ, ∀ j, (fun _ : A => (0:ℕ)) (s j) = i := by
    intro s hs _
    exact hI (Subtype.val ∘ s) hs (fun i => (s i).property)
  obtain ⟨n,hn⟩ := same_color_good_column (E:=EA) (K:=KA) (c:=fun _ => 0) hn 0
  let R (m : ℕ) : Set (Fin (m+1) → X) := {a |
    (∀ i, E (a 0) (a i)) ∧ ¬ (⋂ i, (K n (a i) : Set Y)).Nonempty}
  have hR (m : ℕ) : MeasurableSet (R m) := by
    let : MeasurableSpace (Compacts Y) := borel _
    let : BorelSpace (Compacts Y) := ⟨rfl⟩
    have h1 : MeasurableSet {a : Fin (m+1) → X | ∀ i, E (a 0) (a i)} := by
      rw [show {a : Fin (m+1) → X | ∀ i, E (a 0) (a i)} =
        ⋂ i : Fin (m+1), (fun a => (a 0,a i)) ⁻¹' {p : X × X | E p.1 p.2} by aesop]
      exact MeasurableSet.iInter fun i => ((measurable_pi_apply 0).prodMk (measurable_pi_apply i)) hE
    have hm : Measurable (fun a : Fin (m+1) → X => fun i => K n (a i)) :=
      Measurable.of_eval (fun i => (hK n).comp (measurable_pi_apply i))
    exact h1.inter ((hm (finite_intersection_hit_closed (Y:=Y) (m+1)).measurableSet).compl)
  have hIA (m : ℕ) : ∀ a ∈ R m, ¬ ∀ i, a i ∈ A := by
    intro a ha hA'
    let b (i : Fin (m+1)) : A := ⟨a i,hA' i⟩
    exact ha.2 (hn (b 0) (m+1) b (fun i => ⟨ha.1 i,rfl⟩))
  choose C hCm hCA hCR using fun m =>
    finite_analytic_avoidance A hA (m+1) (R m) (hR m).analyticSet (hIA m)
  refine ⟨⋂ m, C m,MeasurableSet.iInter hCm,fun x hx => mem_iInter.mpr (fun m => hCA m hx),?_⟩
  intro s hs hsb
  obtain ⟨m,j,hj,hm⟩ := hs n
  exact hCR m (s ∘ j) ⟨hj,hm⟩ (fun i => mem_iInter.mp (hsb (j i)) m)

end

#print axioms finite_analytic_avoidance
#print axioms analytic_independent_borel_hull
end InvariantsUniversality.CompactIncompatibility


-- exact source: IUCompactConflictDigitReaderStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory
open InvariantsUniversality.CompactIncompatibility (analytic_inter)
open scoped Classical

section
variable {A : Type u} (tag : ℕ → A ⊕ Bool) (base : A → Set (ℕ × ℕ))

def ReadSign (b : Bool) : Set (NatSyntax × (ℕ × ℕ)) :=
  {p | ∃ r : List ℕ → Bool, TruthRecord base (interpretTags tag p.1) p.2 r ∧ r [] = b}

def ReadGraph : Set (NatSyntax × Baire) :=
  {p | ∀ k, (p.1,k,p.2 k) ∈ ReadSign tag base true}

def InvalidDigitReader : Set NatSyntax :=
  {p | ¬ rawValid (interpretTags tag p) ∨
    (∃ k d e, d≠e ∧ (p,k,d) ∈ ReadSign tag base true ∧ (p,k,e) ∈ ReadSign tag base true) ∨
    ∃ k, ∀ d, (p,k,d) ∈ ReadSign tag base false}

theorem invalidDigitReader_analytic [Countable A] (hbase : ∀ a, MeasurableSet (base a)) :
    AnalyticSet (InvalidDigitReader tag base) := by
  have hSign (b : Bool) (k d : ℕ) : AnalyticSet {p | (p,k,d) ∈ ReadSign tag base b} :=
    (truthSign_analytic tag base hbase b).preimage (continuous_id.prodMk continuous_const)
  let B (k d e : ℕ) : Set NatSyntax :=
    if d=e then ∅ else {p | (p,k,d) ∈ ReadSign tag base true} ∩ {p | (p,k,e) ∈ ReadSign tag base true}
  have hB (k d e : ℕ) : AnalyticSet (B k d e) := by
    by_cases h : d=e
    · simpa only [B,ite_eq_left h] using (analyticSet_empty : AnalyticSet (∅:Set NatSyntax))
    · simpa only [B,ite_eq_right h] using analytic_inter (hSign true k d) (hSign true k e)
  let R : Fin 3 → Set NatSyntax := ![{p | ¬ rawValid (interpretTags tag p)},
    ⋃ k, ⋃ d, ⋃ e, B k d e, ⋃ k, ⋂ d, {p | (p,k,d) ∈ ReadSign tag base false}]
  have hR : ∀ i : Fin 3, AnalyticSet (R i) := by
    intro i
    fin_cases i
    · exact rawInvalid_analytic tag
    · exact AnalyticSet.iUnion fun k => AnalyticSet.iUnion fun d => AnalyticSet.iUnion (hB k d)
    · exact AnalyticSet.iUnion fun k => AnalyticSet.iInter (hSign false k)
  convert AnalyticSet.iUnion hR using 1
  ext p
  simp [R,B,InvalidDigitReader,Fin.exists_fin_succ]

theorem ReadGraph_analytic [Countable A] (hbase : ∀ a, MeasurableSet (base a)) :
    AnalyticSet (ReadGraph tag base) := by
  rw [show ReadGraph tag base = ⋂ k : ℕ, (fun p : NatSyntax × Baire => (p.1,k,p.2 k)) ⁻¹'
      ReadSign tag base true by ext p; simp [ReadGraph]]
  exact AnalyticSet.iInter fun k =>
    (truthSign_analytic tag base hbase true).preimage (continuous_fst.prodMk
      (continuous_const.prodMk ((continuous_apply k).comp continuous_snd)))

theorem validDigitReader_unique (p : NatSyntax) (hp : p ∉ InvalidDigitReader tag base) :
    ∃! z : Baire, (p,z) ∈ ReadGraph tag base := by
  classical
  have hr : rawValid (interpretTags tag p) := by
    by_contra hn
    exact hp (Or.inl hn)
  have exist (k : ℕ) : ∃ d, (p,k,d) ∈ ReadSign tag base true := by
    by_contra! h
    apply hp
    right
    right
    refine ⟨k,fun d => (truthNegative_iff base hr (k,d)).mpr ?_⟩
    exact fun hd => h d ((truthPositive_iff base hr (k,d)).mpr hd)
  choose z hz using exist
  refine ⟨z,hz,?_⟩
  intro w hw
  funext k
  by_contra h
  exact hp (Or.inr (Or.inl ⟨k,w k,z k,h,hw k,hz k⟩))

/-- Restricted coanalytic quantification over the unique output of an
actual well-founded digit reader. Invalid, nonfunctional, and nontotal
readers are rejected; neither restricted quantification over all
hyperarithmetic outputs nor effective compact decomposition is assumed. -/
theorem restricted_readGraph_coanalytic [Countable A] (hbase : ∀ a, MeasurableSet (base a))
    (badOutput : Set (NatSyntax × Baire)) (hBad : AnalyticSet badOutput) :
    AnalyticSet {p : NatSyntax | ¬ (p ∉ InvalidDigitReader tag base ∧
      ∃ z, (p,z) ∈ ReadGraph tag base ∧ (p,z) ∉ badOutput)} := by
  let R : Bool → Set NatSyntax := fun b => if b then InvalidDigitReader tag base
    else Prod.fst '' (ReadGraph tag base ∩ badOutput)
  have hR : ∀ b, AnalyticSet (R b) := by
    intro b
    cases b
    · exact (analytic_inter (ReadGraph_analytic tag base hbase) hBad).image_of_continuous continuous_fst
    · exact invalidDigitReader_analytic tag base hbase
  have hR' : AnalyticSet (InvalidDigitReader tag base ∪ Prod.fst '' (ReadGraph tag base ∩ badOutput)) := by
    convert AnalyticSet.iUnion hR using 1
    ext p
    simp [R,Bool.exists_bool,or_comm]
  convert hR' using 1
  ext p
  by_cases hp : p ∈ InvalidDigitReader tag base
  · simp [hp]
  · obtain ⟨z,hz,hu⟩ := validDigitReader_unique tag base p hp
    simp only [mem_ofPred_eq,not_false_eq_true,true_and,mem_union,hp,false_or]
    constructor
    · intro h
      exact ⟨(p,z),⟨hz,by_contra (fun hn => h ⟨z,hz,hn⟩)⟩,rfl⟩
    · rintro ⟨⟨p',w⟩,⟨hw,hb⟩,rfl⟩ ⟨v,hv,hvb⟩
      have he : v=w := (hu _ hv).trans (hu _ hw).symm
      exact hvb (he.symm ▸ hb)

#print axioms invalidDigitReader_analytic
#print axioms validDigitReader_unique
#print axioms restricted_readGraph_coanalytic
end

end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictSignedDigitBankStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory
open scoped Classical

theorem raw_decode_preimage {A : Type u} {X : Type v} {Y : Type w}
    (base : A → Set Y) (f : X → Y) {c : Syntax A} {p : List ℕ} (h : Acc (treeStep c) p) :
    decodeAt (fun a => f ⁻¹' base a) c p h = f ⁻¹' decodeAt base c p h := by
  induction h with
  | intro p h ih =>
    rcases he : c p with a | _ | _
    · rw [decodeAt_leaf _ _ he,decodeAt_leaf _ _ he]
    · rw [decodeAt_negate _ _ he,decodeAt_negate _ _ he,preimage_compl,
        ih _ ⟨0,rfl,Or.inr ⟨he,rfl⟩⟩]
    · rw [decodeAt_join _ _ he,decodeAt_join _ _ he,preimage_iUnion]
      exact iUnion_congr fun n => ih _ ⟨n,rfl,Or.inl he⟩

namespace PairedSeparator

def digitPoint (a : ℕ×ℕ) : Baire := fun n => if n=0 then a.1 else if n=1 then a.2 else 0

def digitBasic (a : SepAtom) : Set (ℕ×ℕ) := digitPoint ⁻¹' sepBasic a

theorem digitBasic_borel (a : SepAtom) : MeasurableSet (digitBasic a) :=
  Set.Countable.measurableSet (Set.to_countable _)

/-- Completeness of the explicit numeric reader bank for all single-real
digit graphs that have two literal total signed oracle-tree presentations
relative to the same parameter. The conclusion is for the actual raw
numeric evaluator and its uniqueness and totality guards. -/
theorem signed_digit_oracle_bank :
    ∃ bank : ℕ → Baire → NatSyntax, (∀ n, Measurable (bank n)) ∧
      ∀ (M N : OracleRegister.Program), ∃ n, ∀ (p : Baire) (z : Baire)
        (_ : OracleRegister.Total M p) (_ : OracleRegister.Total N p),
        Projection (oracleFlags N p) = (Projection (oracleFlags M p))ᶜ →
        (∀ k d, digitPoint (k,d) ∈ Projection (oracleFlags M p) ↔ z k=d) →
        bank n p ∉ InvalidDigitReader sepDecode digitBasic ∧
          (bank n p,z) ∈ ReadGraph sepDecode digitBasic := by
  obtain ⟨bank,hB,hAll⟩ := signed_oracle_bank
  refine ⟨bank,hB,?_⟩
  intro M N
  obtain ⟨n,hn⟩ := hAll M N
  refine ⟨n,?_⟩
  intro p z hM hN hC hD
  obtain ⟨hv,hEq⟩ := hn p hM hN hC
  have he' : decodeRoot digitBasic (interpretTags sepDecode (bank n p)) hv =
      digitPoint ⁻¹' Projection (oracleFlags M p) :=
    (raw_decode_preimage sepBasic digitPoint hv).trans (congrArg (digitPoint ⁻¹' ·) hEq)
  have hpos (k d : ℕ) : (bank n p,k,d) ∈ ReadSign sepDecode digitBasic true ↔ z k=d := by
    refine (truthPositive_iff digitBasic hv (k,d)).trans ?_
    change (k,d) ∈ decodeRoot digitBasic (interpretTags sepDecode (bank n p)) hv ↔ _
    rw [he']
    exact hD k d
  have hneg (k d : ℕ) : (bank n p,k,d) ∈ ReadSign sepDecode digitBasic false ↔ z k≠d := by
    refine (truthNegative_iff digitBasic hv (k,d)).trans (not_congr ?_)
    change (k,d) ∈ decodeRoot digitBasic (interpretTags sepDecode (bank n p)) hv ↔ _
    rw [he']
    exact hD k d
  refine ⟨?_,fun k => (hpos k (z k)).mpr rfl⟩
  rintro (h | ⟨k,d,e,hd,hkd,hke⟩ | ⟨k,h⟩)
  · exact h hv
  · exact hd (((hpos k d).mp hkd).symm.trans ((hpos k e).mp hke))
  · exact ((hneg k (z k)).mp (h (z k))) rfl

end PairedSeparator
#print axioms PairedSeparator.signed_digit_oracle_bank
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictHardnessWideCodeStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory TopologicalSpace
open scoped Classical

def mapRawAtoms {A : Type u} {B : Type v} (f : A→B) (c : Syntax A) : Syntax B :=
  fun t => (c t).map f id

theorem mapRawAtoms_step {A : Type u} {B : Type v} (f : A→B) (c : Syntax A) :
    treeStep (mapRawAtoms f c)=treeStep c := by
  funext a b
  unfold treeStep
  cases h : c b <;> simp [mapRawAtoms,permitted,h]

theorem mapRawAtoms_acc {A : Type u} {B : Type v} (f : A→B) (c : Syntax A)
    {w : List ℕ} (h : Acc (treeStep c) w) : Acc (treeStep (mapRawAtoms f c)) w :=
  (mapRawAtoms_step f c).symm ▸ h

theorem mapRawAtoms_decode {A : Type u} {B : Type v} {X : Type w}
    (f : A→B) (base : B→Set X) (c : Syntax A)
    {w : List ℕ} (h : Acc (treeStep c) w) :
    decodeAt base (mapRawAtoms f c) w (mapRawAtoms_acc f c h) =
      decodeAt (base ∘ f) c w h := by
  induction h with
  | intro p h ih =>
    cases he : c p with
    | inl a =>
      have hm : mapRawAtoms f c p=.inl (f a) := by simp [mapRawAtoms,he]
      rw [decodeAt_leaf _ _ hm,decodeAt_leaf _ _ he]
      rfl
    | inr b =>
      cases b
      · have hm : mapRawAtoms f c p=.inr false := by simp [mapRawAtoms,he]
        rw [decodeAt_negate _ _ hm,decodeAt_negate _ _ he]
        congr 1
        exact ih _ ⟨0,rfl,Or.inr ⟨he,rfl⟩⟩
      · have hm : mapRawAtoms f c p=.inr true := by simp [mapRawAtoms,he]
        rw [decodeAt_join _ _ hm,decodeAt_join _ _ he]
        exact iUnion_congr fun j => ih _ ⟨j,rfl,Or.inl he⟩

def widePairBasic (a : PairAtom) : Set (Baire×Baire) :=
  (fun x => (decodeSource x.1,decodeSource x.2)) ⁻¹' pairBasic a

def wideFieldBasic : Option Atom → Set (Baire×Baire)
  | none => Prod.snd ⁻¹' Bits
  | some a => (fun x => (decodeSource x.1,decodeBits x.2)) ⁻¹' basic a

theorem widePairBasic_borel (a : PairAtom) : MeasurableSet (widePairBasic a) :=
  ((decodeSource_continuous.comp continuous_fst).prodMk
    (decodeSource_continuous.comp continuous_snd)).measurable (pairBasic_clopen a).isClosed.measurableSet

theorem wideFieldBasic_borel (a : Option Atom) : MeasurableSet (wideFieldBasic a) := by
  cases a with
  | none => exact continuous_snd.measurable Bits_closed.measurableSet
  | some a =>
    exact ((decodeSource_continuous.comp continuous_fst).prodMk
      (decodeBits_continuous.comp continuous_snd)).measurable (basic_isClopen a).isClosed.measurableSet

def encodeWideTag : Option Atom ⊕ Bool → ℕ
  | .inr false => 0
  | .inr true => 1
  | .inl none => 2
  | .inl (some a) => 3+encodeAtom a

def decodeWideTag : ℕ → Option Atom ⊕ Bool
  | 0 => .inr false
  | 1 => .inr true
  | 2 => .inl none
  | n+3 => .inl (some (decodeAtom n))

theorem decodeWideTag_encodeWideTag (a : Option Atom ⊕ Bool) :
    decodeWideTag (encodeWideTag a)=a := by
  rcases a with (_ | a) | (_ | _)
  all_goals try rfl
  simp [encodeWideTag,decodeWideTag,Nat.add_comm 3,decodeAtom_encodeAtom]

local instance : TopologicalSpace (Option Atom) := ⊥
local instance : DiscreteTopology (Option Atom) := ⟨rfl⟩

def wideFieldSyntax (c : NatSyntax) : Syntax (Option Atom) :=
  both (leaf none) (mapRawAtoms some (interpretTags decodeTag c))

def wideFieldCode (c : NatSyntax) : NatSyntax :=
  fun i => encodeWideTag (wideFieldSyntax c (wordAt i))

theorem wideFieldCode_continuous : Continuous wideFieldCode := by
  have hm : Continuous (fun c : NatSyntax => mapRawAtoms some (interpretTags decodeTag c)) := by
    apply continuous_pi
    intro w
    exact (continuous_of_discreteTopology (f := fun n => (decodeTag n).map some id)).comp
      (continuous_apply (Encodable.encode w))
  have hS : Continuous wideFieldSyntax :=
    continuous_both continuous_const hm
  exact continuous_pi fun i => (continuous_of_discreteTopology (f:=encodeWideTag)).comp
    ((continuous_apply (wordAt i)).comp hS)

theorem wideFieldCode_interpret (c : NatSyntax) :
    interpretTags decodeWideTag (wideFieldCode c)=wideFieldSyntax c := by
  funext w
  simp [interpretTags,wideFieldCode,wordAt,decodeWideTag_encodeWideTag]

theorem wideFieldCode_decode (c : NatSyntax) (h : rawValid (interpretTags decodeTag c)) :
    ∃ hw : rawValid (interpretTags decodeWideTag (wideFieldCode c)),
      decodeAt wideFieldBasic (interpretTags decodeWideTag (wideFieldCode c)) [] hw =
        (Prod.snd ⁻¹' Bits) ∩ (fun x => (decodeSource x.1,decodeBits x.2)) ⁻¹'
          decodeAt basic (interpretTags decodeTag c) [] h := by
  rw [wideFieldCode_interpret]
  let ha := raw_valid_leaf (none : Option Atom)
  let hb := mapRawAtoms_acc some (interpretTags decodeTag c) h
  refine ⟨raw_valid_both ha hb,?_⟩
  change decodeRoot wideFieldBasic (both (leaf none) (mapRawAtoms some (interpretTags decodeTag c)))
    (raw_valid_both ha hb)=_
  rw [decodeRoot_both _ _ _ ha hb,decodeRoot_leaf]
  apply congrArg (fun T : Set (Baire×Baire) => (Prod.snd ⁻¹' Bits) ∩ T)
  exact (mapRawAtoms_decode some wideFieldBasic _ h).trans
    (raw_decode_preimage basic (fun x : Baire×Baire => (decodeSource x.1,decodeBits x.2)) h)

theorem widePairCode_decode :
    ∃ hE : rawValid (interpretTags decodePairTag fixedRawPair),
      decodeAt widePairBasic (interpretTags decodePairTag fixedRawPair) [] hE =
        {q | fixedBaireRelation q.1 q.2} := by
  obtain ⟨hE,h⟩ := fixedRawPair_valid
  refine ⟨hE,?_⟩
  refine (raw_decode_preimage pairBasic (fun q : Baire×Baire =>
    (decodeSource q.1,decodeSource q.2)) hE).trans ?_
  rw [h]
  ext ⟨x,y⟩
  rfl

#print axioms wideFieldCode_decode
#print axioms widePairCode_decode
end InvariantsUniversality.CompactIncompatibility.TreeLower

-- exact source: IUCompactConflictHardnessBaireExactStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory TopologicalSpace
open JPCube (Cantor)
open scoped Classical

/-- The fixed hyperfinite obstruction uses Baire space on both sides.
The field still has only countably many allowed points in every fiber:
the fixed closed bit-range guard is imposed outside the transported
Boolean code, not inside its negated atoms. -/
theorem fixedBaire_actual_pair_hardness {S : Set Baire} (hS : AnalyticSet Sᶜ) :
    ∃ f : Baire→PairCode, Continuous f ∧ (∀ a, (f a).1=fixedRawPair) ∧
      ∀ a, f a∈WellFormedPair decodePairTag decodeWideTag widePairBasic wideFieldBasic ∧
      ∃ hP : rawValid (interpretTags decodeWideTag (f a).2),
        (a∈S ↔ ∃ g : Baire→Baire, Measurable g ∧
          (∀ x y, fixedBaireRelation x y → g x=g y) ∧
          (∀ x, (x,g x)∈decodeAt wideFieldBasic (interpretTags decodeWideTag (f a).2) [] hP)) ∧
        ∀ x, ({z | (x,z)∈decodeAt wideFieldBasic (interpretTags decodeWideTag (f a).2) [] hP} : Set Baire).Nonempty ∧
          ({z | (x,z)∈decodeAt wideFieldBasic (interpretTags decodeWideTag (f a).2) [] hP} : Set Baire).Countable := by
  obtain ⟨f,hf,hFix,hLower⟩ := fixed_hyperfinite_actual_pair_hardness hS
  obtain ⟨hE,hGraph⟩ := widePairCode_decode
  refine ⟨fun a => (fixedRawPair,wideFieldCode (f a).2),
    continuous_const.prodMk (wideFieldCode_continuous.comp hf.snd),fun _ => rfl,?_⟩
  intro a
  obtain ⟨hw,hP,hChoice,hSect⟩ := hLower a
  obtain ⟨hWide,hEq⟩ := wideFieldCode_decode (f a).2 hP
  let oldField := decodeAt basic (interpretTags decodeTag (f a).2) [] hP
  let newField := decodeAt wideFieldBasic (interpretTags decodeWideTag (wideFieldCode (f a).2)) [] hWide
  have hfib (x : Baire) : {z | (x,z)∈newField} = encodeBits '' {z | (decodeSource x,z)∈oldField} := by
    ext z
    change (x,z)∈newField ↔ z∈_
    rw [show newField = _ from hEq]
    constructor
    · rintro ⟨hz,hfield⟩
      exact ⟨decodeBits z,hfield,encode_decodeBits hz⟩
    · rintro ⟨w,hw',rfl⟩
      exact ⟨encodeBits_into w,by
        change (decodeSource x,decodeBits (encodeBits w))∈oldField
        rw [decode_encodeBits]
        exact hw'⟩
  have hOldE : decodeAt pairBasic (interpretTags decodePairTag (f a).1) [] hw.choose =
      {p | fixedRelation p.1 p.2} := by
    obtain ⟨_,h⟩ := fixedRawPair_valid
    have H (c : NatSyntax) (hc : rawValid (interpretTags decodePairTag c))
        (he : c=fixedRawPair) :
        decodeAt pairBasic (interpretTags decodePairTag c) [] hc = {p | fixedRelation p.1 p.2} := by
      subst c
      exact h
    exact H (f a).1 hw.choose (hFix a)
  have hInvOld (x y : Source) (hxy : fixedRelation x y) (z : Cantor) :
      (x,z)∈oldField ↔(y,z)∈oldField :=
    hw.choose_spec.choose_spec.2 x y z (hOldE.symm ▸ hxy)
  refine ⟨⟨hE,hWide,?_ ,?_⟩,hWide,?_ ,?_⟩
  · change Equivalence (fun x y => (x,y)∈decodeAt widePairBasic (interpretTags decodePairTag fixedRawPair) [] hE)
    rw [hGraph]
    exact fixedBaireRelation.iseqv
  · intro x y z hxy
    change (x,y)∈decodeAt widePairBasic (interpretTags decodePairTag fixedRawPair) [] hE at hxy
    rw [hGraph] at hxy
    change (x,z)∈newField ↔ (y,z)∈newField
    rw [show newField = _ from hEq]
    exact and_congr_right fun _ => hInvOld (decodeSource x) (decodeSource y) hxy (decodeBits z)
  · constructor
    · intro hs
      obtain ⟨g,hg,hgi,hgV⟩ := hChoice.mp hs
      refine ⟨encodeBits ∘ g ∘ decodeSource,
        encodeBits_continuous.measurable.comp (hg.comp decodeSource_continuous.measurable),?_ ,?_⟩
      · intro x y hxy
        exact congrArg encodeBits (hgi (decodeSource x) (decodeSource y) hxy)
      · intro x
        change (x,encodeBits (g (decodeSource x)))∈newField
        change encodeBits (g (decodeSource x)) ∈ {z | (x,z)∈newField}
        rw [hfib]
        exact ⟨_,hgV _,rfl⟩
    · rintro ⟨g,hg,hgi,hgV⟩
      apply hChoice.mpr
      refine ⟨decodeBits ∘ g ∘ encodeSource,
        decodeBits_continuous.measurable.comp (hg.comp encodeSource_continuous.measurable),?_ ,?_⟩
      · intro x y hxy
        apply congrArg decodeBits
        apply hgi
        change fixedRelation (decodeSource (encodeSource x)) (decodeSource (encodeSource y))
        simpa only [decode_encodeSource] using hxy
      · intro x
        have h : (encodeSource x,g (encodeSource x))∈newField := hgV (encodeSource x)
        rw [show newField = _ from hEq] at h
        simpa only [mem_preimage,decode_encodeSource,Function.comp_apply] using h.2
  · intro x
    change {z | (x,z)∈newField}.Nonempty ∧ {z | (x,z)∈newField}.Countable
    rw [hfib]
    exact ⟨(hSect (decodeSource x)).1.image encodeBits,(hSect (decodeSource x)).2.image encodeBits⟩

#print axioms fixedBaire_actual_pair_hardness
end InvariantsUniversality.CompactIncompatibility.TreeLower

-- exact source: IUCompactConflictClosedLocalReadStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.ClosedLocalRead
open Set Function
open PairedSeparator

/-- A finite adaptive calculation, accessing the two reals only by
explicit natural addresses. Each positively evaluated node is replayable
on any sufficiently long pair of prefixes. -/
inductive Read (A : Type) where
  | pure : A → Read A
  | input : ℕ → (ℕ → Read A) → Read A
  | witness : ℕ → (ℕ → Read A) → Read A

def Read.eval {A : Type} (x z : Baire) : Read A → A
  | .pure a => a
  | .input i f => (f (x i)).eval x z
  | .witness i f => (f (z i)).eval x z

def Read.partial {A : Type} (p q : List ℕ) : Read A → Option A
  | .pure a => some a
  | .input i f => (p[i]?).bind fun a => (f a).partial p q
  | .witness i f => (q[i]?).bind fun a => (f a).partial p q

theorem prefixOf_getElem?_eq {x : Baire} {n i : ℕ} (h : i<n) :
    (prefixOf x n)[i]? = some (x i) := by
  have h' : i<(prefixOf x n).length := by simpa [prefixOf] using h
  rw [List.getElem?_eq_getElem h']
  simp [prefixOf]

theorem Read.partial_correct {A : Type} (r : Read A) (x z : Baire) (n : ℕ) :
    ∀ a, r.partial (prefixOf x n) (prefixOf z n)=some a → r.eval x z=a := by
  induction r with
  | pure b =>
    intro a h
    exact Option.some.inj h
  | input i f ih =>
    intro a h
    by_cases hi : i<n
    · rw [Read.partial,prefixOf_getElem?_eq hi] at h
      exact ih (x i) a h
    · rw [Read.partial,List.getElem?_eq_none (by simpa [prefixOf] using Nat.le_of_not_gt hi)] at h
      contradiction
  | witness i f ih =>
    intro a h
    by_cases hi : i<n
    · rw [Read.partial,prefixOf_getElem?_eq hi] at h
      exact ih (z i) a h
    · rw [Read.partial,List.getElem?_eq_none (by simpa [prefixOf] using Nat.le_of_not_gt hi)] at h
      contradiction

theorem Read.partial_eventually {A : Type} (r : Read A) (x z : Baire) :
    ∃ b, ∀ n≥b, r.partial (prefixOf x n) (prefixOf z n)=some (r.eval x z) := by
  induction r with
  | pure a => exact ⟨0,fun _ _ => rfl⟩
  | input i f ih =>
    obtain ⟨b,hb⟩ := ih (x i)
    refine ⟨max (i+1) b,fun n hn => ?_⟩
    have hi : i<n := (Nat.lt_succ_self i).trans_le ((le_max_left _ _).trans hn)
    rw [Read.eval,Read.partial,prefixOf_getElem?_eq hi]
    exact hb n ((le_max_right _ _).trans hn)
  | witness i f ih =>
    obtain ⟨b,hb⟩ := ih (z i)
    refine ⟨max (i+1) b,fun n hn => ?_⟩
    have hi : i<n := (Nat.lt_succ_self i).trans_le ((le_max_left _ _).trans hn)
    rw [Read.eval,Read.partial,prefixOf_getElem?_eq hi]
    exact hb n ((le_max_right _ _).trans hn)

def testsFlags (F : ℕ → Read Bool) : Flags :=
  fun q => decide (∀ i : Fin q.1.length, (F i.val).partial q.1 q.2 ≠ some false)

/-- Arbitrarily delayed reads are not confused with failed tests. The
finite prefix flags are genuinely pointwise, not a Borel code for an
already known analytic projection. -/
theorem testsFlags_project (F : ℕ → Read Bool) :
    Projection (testsFlags F) = {x | ∃ z, ∀ i, (F i).eval x z=true} := by
  ext x
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,fun i => ?_⟩
    obtain ⟨b,hb⟩ := (F i).partial_eventually x z
    let n := max (i+1) b
    have hin : i<n := (Nat.lt_succ_self i).trans_le (le_max_left _ _)
    have hF : ∀ j : Fin (prefixOf x n).length, (F j.val).partial (prefixOf x n) (prefixOf z n) ≠ some false :=
      of_decide_eq_true (hz n)
    have h := hF ⟨i,by simpa [prefixOf] using hin⟩
    change (F i).partial (prefixOf x n) (prefixOf z n) ≠ some false at h
    rw [hb n (le_max_right _ _),ne_eq,Option.some.injEq] at h
    simpa only [Bool.not_eq_false] using h
  · rintro ⟨z,hz⟩
    refine ⟨z,fun n => decide_eq_true (fun i hi => ?_)⟩
    have h := (F i.val).partial_correct x z n false hi
    rw [hz] at h
    contradiction

def Read.bind {A B : Type} (r : Read A) (f : A → Read B) : Read B :=
  match r with
  | .pure a => f a
  | .input i g => .input i (fun j => (g j).bind f)
  | .witness i g => .witness i (fun j => (g j).bind f)

@[simp] theorem Read.eval_bind {A B : Type} (x z : Baire) (r : Read A) (f : A → Read B) :
    (r.bind f).eval x z=(f (r.eval x z)).eval x z := by
  induction r with
  | pure a => rfl
  | input i g ih => exact ih (x i)
  | witness i g ih => exact ih (z i)

#print axioms testsFlags_project
end InvariantsUniversality.CompactIncompatibility.TreeLower.ClosedLocalRead


-- exact source: IUCompactConflictOracleArithmeticStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function
open ClosedLocalRead

/-- Syntax for one fixed numerical oracle, pairing, composition,
primitive recursion, and partial minimization. The clocked evaluator
below is a new explicit arithmetic intermediate language; it is not
identified with the earlier register-machine bank. -/
inductive Expr where
  | zero | succ | left | right | oracle
  | pair : Expr → Expr → Expr
  | comp : Expr → Expr → Expr
  | prim : Expr → Expr → Expr
  | mu : Expr → Expr

def SuccessExtends {A : Type} (u v : Option A) : Prop :=
  ∀ a, u=some a → v=some a

theorem extends_refl {A : Type} (a : Option A) : SuccessExtends a a := fun _ h => h

theorem extends_bind {A B : Type} {u v : Option A} (h : SuccessExtends u v)
    {f g : A → Option B} (h' : ∀ a, SuccessExtends (f a) (g a)) :
    SuccessExtends (u.bind f) (v.bind g) := by
  intro b hb
  cases hu : u with
  | none => rw [hu] at hb; contradiction
  | some a =>
    rw [h a hu]
    rw [hu] at hb
    exact h' a b hb

/-- A known positive result permits continuing. An undefined earlier
test cannot be skipped when certifying a later zero. -/
def boundedSearch (f : ℕ → Option ℕ) : ℕ → ℕ → Option ℕ
  | 0,_ => none
  | N+1,i =>
    match f i with
    | none => none
    | some 0 => some i
    | some (_+1) => boundedSearch f N (i+1)

theorem boundedSearch_extends {f g : ℕ → Option ℕ}
    (h : ∀ i, SuccessExtends (f i) (g i)) {m N : ℕ} (hN : m≤N) (i : ℕ) :
    SuccessExtends (boundedSearch f m i) (boundedSearch g N i) := by
  induction m generalizing N i with
  | zero => intro a ha; contradiction
  | succ m ih =>
    cases N with
    | zero => omega
    | succ N =>
      intro a ha
      cases hf : f i with
      | none => rw [boundedSearch,hf] at ha; contradiction
      | some z =>
        have hg := h i z hf
        cases z with
        | zero => simpa only [boundedSearch,hf,hg] using ha
        | succ z =>
          rw [boundedSearch,hf] at ha
          rw [boundedSearch,hg]
          exact ih (Nat.le_of_succ_le_succ hN) (i+1) a ha

def evalFuel (p : Baire) : ℕ → Expr → ℕ → Option ℕ
  | 0,_,_ => none
  | F+1,c,i =>
    match c with
    | .zero => some 0
    | .succ => some (i+1)
    | .left => some (Nat.unpair i).1
    | .right => some (Nat.unpair i).2
    | .oracle => some (p i)
    | .pair a b => (evalFuel p F a i).bind fun m =>
      (evalFuel p F b i).bind fun n => some (Nat.pair m n)
    | .comp a b => (evalFuel p F b i).bind (evalFuel p F a)
    | .prim a b =>
      let (x,n) := Nat.unpair i
      match n with
      | 0 => evalFuel p F a x
      | n+1 => (evalFuel p F (.prim a b) (Nat.pair x n)).bind fun r =>
        evalFuel p F b (Nat.pair x (Nat.pair n r))
    | .mu a => boundedSearch (fun n => evalFuel p F a (Nat.pair i n)) (F+1) 0

theorem evalFuel_succ_extends (p : Baire) (F : ℕ) :
    ∀ c i, SuccessExtends (evalFuel p F c i) (evalFuel p (F+1) c i) := by
  induction F with
  | zero => intro c i a ha; contradiction
  | succ F ih =>
    intro c i
    cases c with
    | zero | succ | left | right | oracle => exact extends_refl _
    | pair a b =>
      exact extends_bind (ih a i) (fun _ => extends_bind (ih b i) (fun _ => extends_refl _))
    | comp a b =>
      exact extends_bind (ih b i) (ih a)
    | prim a b =>
      simp only [evalFuel]
      rcases Nat.unpair i with ⟨x,n⟩
      cases n with
      | zero => exact ih a x
      | succ n => exact extends_bind (ih (.prim a b) (Nat.pair x n)) (fun r => ih b _)
    | mu a =>
      exact boundedSearch_extends (fun n => ih a (Nat.pair i n)) (Nat.le_succ _) 0

theorem evalFuel_extends (p : Baire) {F G : ℕ} (h : F≤G) (c : Expr) (i : ℕ) :
    SuccessExtends (evalFuel p F c i) (evalFuel p G c i) := by
  induction G,h using Nat.le_induction with
  | base => exact extends_refl _
  | succ G h ih =>
    intro a ha
    exact evalFuel_succ_extends p G c i a (ih a ha)

def Evaluates (p : Baire) (c : Expr) (i a : ℕ) : Prop := ∃ F, evalFuel p F c i=some a

theorem evaluates_unique {p : Baire} {c : Expr} {i a b : ℕ}
    (ha : Evaluates p c i a) (hb : Evaluates p c i b) : a=b := by
  obtain ⟨F,hF⟩ := ha
  obtain ⟨G,hG⟩ := hb
  exact Option.some.inj ((evalFuel_extends p (le_max_left F G) c i a hF).symm.trans
    (evalFuel_extends p (le_max_right F G) c i b hG))

theorem evaluates_comp {p : Baire} {a b : Expr} {i z : ℕ} :
    Evaluates p (.comp a b) i z ↔ ∃ y, Evaluates p b i y ∧ Evaluates p a y z := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · cases he : evalFuel p F b i with
      | none => rw [evalFuel,he] at h; contradiction
      | some y =>
        rw [evalFuel,he] at h
        exact ⟨y,⟨F,he⟩,⟨F,h⟩⟩
  · rintro ⟨y,⟨F,hF⟩,⟨G,hG⟩⟩
    refine ⟨max F G+1,?_⟩
    rw [evalFuel,evalFuel_extends p (le_max_left F G) b i y hF]
    exact evalFuel_extends p (le_max_right F G) a y z hG

theorem evaluates_prim_zero {p : Baire} {a b : Expr} {x z : ℕ} :
    Evaluates p (.prim a b) (Nat.pair x 0) z ↔ Evaluates p a x z := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · exact ⟨F,by simpa only [evalFuel,Nat.unpair_pair] using h⟩
  · rintro ⟨F,h⟩
    exact ⟨F+1,by simpa only [evalFuel,Nat.unpair_pair] using h⟩

theorem evaluates_prim_succ {p : Baire} {a b : Expr} {x n z : ℕ} :
    Evaluates p (.prim a b) (Nat.pair x (n+1)) z ↔
      ∃ y, Evaluates p (.prim a b) (Nat.pair x n) y ∧ Evaluates p b (Nat.pair x (Nat.pair n y)) z := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · simp only [evalFuel,Nat.unpair_pair] at h
      cases he : evalFuel p F (.prim a b) (Nat.pair x n) with
      | none => rw [he] at h; contradiction
      | some y => rw [he] at h; exact ⟨y,⟨F,he⟩,⟨F,h⟩⟩
  · rintro ⟨y,⟨F,hF⟩,⟨G,hG⟩⟩
    refine ⟨max F G+1,?_⟩
    simp only [evalFuel,Nat.unpair_pair]
    rw [evalFuel_extends p (le_max_left F G) (.prim a b) (Nat.pair x n) y hF]
    exact evalFuel_extends p (le_max_right F G) b (Nat.pair x (Nat.pair n y)) z hG

#print axioms evalFuel_extends
#print axioms evaluates_unique
#print axioms evaluates_comp
#print axioms evaluates_prim_succ
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic


-- exact source: IUCompactConflictOraclePrimrecStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function

theorem evaluates_pair (p : Baire) {f g : Expr} {i u v : ℕ}
    (hF : Evaluates p f i u) (hG : Evaluates p g i v) :
    Evaluates p (.pair f g) i (Nat.pair u v) := by
  obtain ⟨F,hf⟩ := hF
  obtain ⟨G,hg⟩ := hG
  refine ⟨max F G+1,?_⟩
  rw [evalFuel,evalFuel_extends p (le_max_left F G) f i u hf]
  change (evalFuel p (max F G) g i).bind (fun y => some (Nat.pair u y)) = _
  rw [evalFuel_extends p (le_max_right F G) g i v hg]
  rfl

/-- Genuine arithmetic compiler for the fixed stock primitive recursive
calculus: one closed program works at every oracle, without adding
the function as an oracle. -/
theorem primrec_compile {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ c : Expr, ∀ p i, Evaluates p c i (f i) := by
  induction hf with
  | zero => exact ⟨.zero,fun _ _ => ⟨1,rfl⟩⟩
  | succ => exact ⟨.succ,fun _ _ => ⟨1,rfl⟩⟩
  | left => exact ⟨.left,fun _ _ => ⟨1,rfl⟩⟩
  | right => exact ⟨.right,fun _ _ => ⟨1,rfl⟩⟩
  | @pair f g _ _ ihf ihg =>
    obtain ⟨a,ha⟩ := ihf
    obtain ⟨b,hb⟩ := ihg
    exact ⟨.pair a b,fun p i => evaluates_pair p (ha p i) (hb p i)⟩
  | @comp f g _ _ ihf ihg =>
    obtain ⟨a,ha⟩ := ihf
    obtain ⟨b,hb⟩ := ihg
    exact ⟨.comp a b,fun p i => evaluates_comp.mpr ⟨g i,hb p i,ha p _⟩⟩
  | @prec f g _ _ ihf ihg =>
    obtain ⟨a,ha⟩ := ihf
    obtain ⟨b,hb⟩ := ihg
    refine ⟨.prim a b,fun p i => ?_⟩
    have h (x n : ℕ) : Evaluates p (.prim a b) (Nat.pair x n)
        (n.rec (f x) (fun k r => g (Nat.pair x (Nat.pair k r)))) := by
      induction n with
      | zero => exact evaluates_prim_zero.mpr (ha p x)
      | succ k ih => exact evaluates_prim_succ.mpr ⟨_,ih,hb p _⟩
    simpa only [Nat.pair_unpair] using h (Nat.unpair i).1 (Nat.unpair i).2

theorem primrec_compile_exact {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ c : Expr, ∀ p i a, Evaluates p c i a ↔ f i=a := by
  obtain ⟨c,hc⟩ := primrec_compile hf
  exact ⟨c,fun p i a => ⟨fun h => evaluates_unique (hc p i) h,fun h => h ▸ hc p i⟩⟩

#print axioms primrec_compile_exact
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic


-- exact source: IUCompactConflictOracleArithmeticReadStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function ClosedLocalRead
open scoped Classical

theorem boundedSearch_exact (f : ℕ → Option ℕ) (N i a : ℕ) :
    boundedSearch f N i=some a ↔ i ≤ a ∧ a < i + N ∧ f a=some 0 ∧
      ∀ j, i≤j → j<a → ∃ n, 0<n ∧ f j=some n := by
  induction N generalizing i with
  | zero => simp [boundedSearch]; omega
  | succ N ih =>
    cases he : f i with
    | none =>
      rw [boundedSearch,he]
      constructor
      · intro h; contradiction
      · rintro ⟨hia,_,h0,hPrev⟩
        rcases eq_or_lt_of_le hia with h | h
        · subst a; rw [he] at h0; contradiction
        · obtain ⟨n,_,hn⟩ := hPrev i le_rfl h
          rw [he] at hn
          contradiction
    | some b =>
      cases b with
      | zero =>
        rw [boundedSearch,he]
        constructor
        · intro h
          have h' : i=a := Option.some.inj h
          subst a
          exact ⟨le_rfl,by omega,he,fun j h₁ h₂ => False.elim (h₂.not_ge h₁)⟩
        · rintro ⟨hia,_,_,hPrev⟩
          rcases eq_or_lt_of_le hia with h | h
          · rw [h]
          · obtain ⟨k,hk,hh⟩ := hPrev i le_rfl h
            exact False.elim (by rw [he] at hh; have := Option.some.inj hh; omega)
      | succ b =>
        rw [boundedSearch,he,ih]
        constructor
        · rintro ⟨h₁,h₂,hz,hp⟩
          refine ⟨by omega,by omega,hz,fun j hj hja => ?_⟩
          by_cases hh : j=i
          · subst j; exact ⟨b+1,by omega,he⟩
          · exact hp j (by omega) hja
        · rintro ⟨h₁,h₂,hz,hp⟩
          have hn : i≠a := by
            intro hh
            subst a
            rw [he] at hz
            have h := Option.some.inj hz
            omega
          exact ⟨by omega,by omega,hz,fun j hj hj' => hp j (by omega) hj'⟩

theorem evaluates_mu {p : Baire} {c : Expr} {i a : ℕ} :
    Evaluates p (.mu c) i a ↔ Evaluates p c (Nat.pair i a) 0 ∧
      ∀ j<a, ∃ n, 0<n ∧ Evaluates p c (Nat.pair i j) n := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · obtain ⟨_,_,h0,hp⟩ := (boundedSearch_exact _ _ _ _).mp h
      refine ⟨⟨F,h0⟩,fun j hj => ?_⟩
      obtain ⟨n,hn,he⟩ := hp j (Nat.zero_le _) hj
      exact ⟨n,hn,F,he⟩
  · rintro ⟨⟨F,hF⟩,h⟩
    choose val pos fuel spec using fun j : Fin a => h j.val j.isLt
    let N := max (max a F) ((Finset.univ : Finset (Fin a)).sup fuel)
    refine ⟨N+1,(boundedSearch_exact _ _ _ _).mpr ⟨Nat.zero_le _,?_,?_,?_⟩⟩
    · have hh : a≤N := (le_max_left _ _).trans (le_max_left _ _)
      omega
    · exact evalFuel_extends p ((le_max_right a F).trans (le_max_left _ _)) c _ _ hF
    · intro j _ hj
      let t : Fin a := ⟨j,hj⟩
      have ht : fuel t≤N := (Finset.le_sup (f:=fuel) (Finset.mem_univ t)).trans (le_max_right _ _)
      exact ⟨val t,pos t,evalFuel_extends p ht c _ _ (spec t)⟩

def boundedSearchRead (f : ℕ → Read (Option ℕ)) : ℕ → ℕ → Read (Option ℕ)
  | 0,_ => .pure none
  | N+1,i => (f i).bind fun r =>
    match r with
    | none => .pure none
    | some 0 => .pure (some i)
    | some (_+1) => boundedSearchRead f N (i+1)

theorem boundedSearchRead_exact (f : ℕ → Read (Option ℕ)) (N i : ℕ) (x z : Baire) :
    (boundedSearchRead f N i).eval x z =
      boundedSearch (fun j => (f j).eval x z) N i := by
  induction N generalizing i with
  | zero => rfl
  | succ N ih =>
    rw [boundedSearchRead,Read.eval_bind,boundedSearch]
    rcases (f i).eval x z with (_ | _ | k)
    · rfl
    · rfl
    · exact ih (i+1)

def evalRead (oracle : ℕ → Read ℕ) : ℕ → Expr → ℕ → Read (Option ℕ)
  | 0,_,_ => .pure none
  | F+1,c,i =>
    match c with
    | .zero => .pure (some 0)
    | .succ => .pure (some (i+1))
    | .left => .pure (some (Nat.unpair i).1)
    | .right => .pure (some (Nat.unpair i).2)
    | .oracle => (oracle i).bind (fun n => .pure (some n))
    | .pair a b => (evalRead oracle F a i).bind fun r =>
      match r with
      | none => .pure none
      | some m => (evalRead oracle F b i).bind fun s => .pure (s.map (Nat.pair m))
    | .comp a b => (evalRead oracle F b i).bind fun r =>
      match r with | none => .pure none | some y => evalRead oracle F a y
    | .prim a b =>
      let (x,n) := Nat.unpair i
      match n with
      | 0 => evalRead oracle F a x
      | n+1 => (evalRead oracle F (.prim a b) (Nat.pair x n)).bind fun r =>
        match r with
        | none => .pure none
        | some y => evalRead oracle F b (Nat.pair x (Nat.pair n y))
    | .mu a => boundedSearchRead (fun n => evalRead oracle F a (Nat.pair i n)) (F+1) 0

theorem evalRead_exact (oracle : ℕ → Read ℕ) (x z : Baire) (F : ℕ) :
    ∀ c i, (evalRead oracle F c i).eval x z = evalFuel (fun j => (oracle j).eval x z) F c i := by
  induction F with
  | zero => exact fun _ _ => rfl
  | succ F ih =>
    intro c i
    cases c with
    | zero | succ | left | right => rfl
    | oracle => rw [evalRead,Read.eval_bind]; rfl
    | pair a b =>
      rw [evalRead,evalFuel,Read.eval_bind,ih]
      cases evalFuel (fun j => (oracle j).eval x z) F a i with
      | none => rfl
      | some y =>
        rw [Read.eval_bind,ih]
        cases evalFuel (fun j => (oracle j).eval x z) F b i <;> rfl
    | comp a b =>
      rw [evalRead,evalFuel,Read.eval_bind,ih]
      cases evalFuel (fun j => (oracle j).eval x z) F b i with
      | none => rfl
      | some y => exact ih a y
    | prim a b =>
      simp only [evalRead,evalFuel]
      rcases Nat.unpair i with ⟨a',_ | k⟩
      · exact ih a a'
      · dsimp only
        rw [Read.eval_bind,ih]
        cases evalFuel (fun j => (oracle j).eval x z) F (.prim a b) (Nat.pair a' k) with
        | none => rfl
        | some y => exact ih b _
    | mu a =>
      rw [evalRead,evalFuel,boundedSearchRead_exact]
      simp only [ih]

#print axioms evaluates_mu
#print axioms evalRead_exact
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic


-- exact source: IUCompactConflictOracleRecursiveInStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function

def oracleSet (p : Baire) : Set (ℕ →. ℕ) := {fun i => Part.some (p i)}

def denote (p : Baire) : Expr → ℕ →. ℕ
  | .zero => fun _ => Part.some 0
  | .succ => fun i => Part.some (i+1)
  | .left => fun i => Part.some (Nat.unpair i).1
  | .right => fun i => Part.some (Nat.unpair i).2
  | .oracle => fun i => Part.some (p i)
  | .pair f g => fun i => Nat.pair <$> denote p f i <*> denote p g i
  | .comp f g => fun i => denote p g i >>= denote p f
  | .prim f g => fun i =>
    let (x,n) := Nat.unpair i
    n.rec (denote p f x) fun j prev => prev >>= fun r => denote p g (Nat.pair x (Nat.pair j r))
  | .mu f => fun i => Nat.rfind fun n => (fun m => decide (m=0)) <$> denote p f (Nat.pair i n)

theorem denote_recursiveIn (p : Baire) (c : Expr) : Nat.RecursiveIn (oracleSet p) (denote p c) := by
  induction c with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle => exact .oracle _ (mem_singleton _)
  | pair _ _ hf hg => exact .pair hf hg
  | comp _ _ hf hg => exact .comp hf hg
  | prim _ _ hf hg => exact .prec hf hg
  | mu _ hf => exact .rfind hf

theorem recursiveIn_denoted (p : Baire) {f : ℕ →. ℕ} (h : Nat.RecursiveIn (oracleSet p) f) :
    ∃ c : Expr, denote p c=f := by
  induction h with
  | zero => exact ⟨.zero,rfl⟩
  | succ => exact ⟨.succ,rfl⟩
  | left => exact ⟨.left,rfl⟩
  | right => exact ⟨.right,rfl⟩
  | oracle g hg =>
    have hG : g=(fun i => Part.some (p i)) := hg
    exact ⟨.oracle,hG.symm⟩
  | pair _ _ hA hB =>
    obtain ⟨a,rfl⟩ := hA
    obtain ⟨b,rfl⟩ := hB
    exact ⟨.pair a b,rfl⟩
  | comp _ _ hA hB =>
    obtain ⟨a,rfl⟩ := hA
    obtain ⟨b,rfl⟩ := hB
    exact ⟨.comp a b,rfl⟩
  | prec _ _ hA hB =>
    obtain ⟨a,rfl⟩ := hA
    obtain ⟨b,rfl⟩ := hB
    exact ⟨.prim a b,rfl⟩
  | rfind _ hA =>
    obtain ⟨a,rfl⟩ := hA
    exact ⟨.mu a,rfl⟩

theorem evaluates_pair_iff {p : Baire} {f g : Expr} {i a : ℕ} :
    Evaluates p (.pair f g) i a ↔ ∃ u v, Evaluates p f i u ∧ Evaluates p g i v ∧ Nat.pair u v=a := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · rw [evalFuel] at h
      cases hu : evalFuel p F f i with
      | none => rw [hu] at h; contradiction
      | some u =>
        rw [hu] at h
        cases hv : evalFuel p F g i with
        | none => rw [Option.bind, hv] at h; contradiction
        | some v =>
          change (evalFuel p F g i).bind (fun n => some (Nat.pair u n))=some a at h
          rw [hv] at h
          exact ⟨u,v,⟨F,hu⟩,⟨F,hv⟩,Option.some.inj h⟩
  · rintro ⟨u,v,⟨F,hF⟩,⟨G,hG⟩,rfl⟩
    refine ⟨max F G+1,?_⟩
    rw [evalFuel,evalFuel_extends p (le_max_left F G) f i u hF]
    change (evalFuel p (max F G) g i).bind (fun y => some (Nat.pair u y))=_
    rw [evalFuel_extends p (le_max_right F G) g i v hG]
    rfl

theorem evaluates_denote (p : Baire) (c : Expr) :
    ∀ i a, Evaluates p c i a ↔ a∈denote p c i := by
  induction c with
  | zero | succ | left | right | oracle =>
    intro i a
    simp only [Evaluates,denote,Part.mem_some_iff]
    constructor
    · rintro ⟨(_ | F),h⟩
      · contradiction
      · exact (Option.some.inj h).symm
    · intro h
      exact ⟨1,congrArg some h.symm⟩
  | pair f g hf hg =>
    intro i a
    rw [evaluates_pair_iff]
    change (∃ u v, Evaluates p f i u ∧ Evaluates p g i v ∧ Nat.pair u v=a) ↔
      a ∈ (Part.map Nat.pair (denote p f i)).bind (fun f' => Part.map f' (denote p g i))
    simp only [Part.mem_bind_iff,Part.mem_map_iff,hf,hg]
    constructor
    · rintro ⟨u,v,hu,hv,rfl⟩
      exact ⟨Nat.pair u,⟨u,hu,rfl⟩,v,hv,rfl⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,v,hv,he⟩
      exact ⟨u,v,hu,hv,he⟩
  | comp f g hf hg =>
    intro i a
    rw [evaluates_comp]
    change (∃ y, Evaluates p g i y ∧ Evaluates p f y a) ↔ a ∈ (denote p g i).bind (denote p f)
    exact (exists_congr fun y => and_congr (hg i y) (hf y a)).trans
      (Part.mem_bind_iff (f:=denote p g i) (g:=denote p f) (b:=a)).symm
  | prim f g hf hg =>
    intro i
    have hAux (x n a : ℕ) : Evaluates p (.prim f g) (Nat.pair x n) a ↔
        a ∈ denote p (.prim f g) (Nat.pair x n) := by
      induction n generalizing a with
      | zero =>
        rw [evaluates_prim_zero]
        have hD : denote p (.prim f g) (Nat.pair x 0)=denote p f x := by
          simp only [denote,Nat.unpair_pair]
          rfl
        rw [hD]
        exact hf x a
      | succ n ih =>
        rw [evaluates_prim_succ]
        have hD : denote p (.prim f g) (Nat.pair x (n+1)) =
          (denote p (.prim f g) (Nat.pair x n)).bind (fun y =>
            denote p g (Nat.pair x (Nat.pair n y))) := by simp only [denote,Nat.unpair_pair]; rfl
        rw [hD,Part.mem_bind_iff]
        exact exists_congr fun y => and_congr (ih y) (hg _ a)
    simpa only [Nat.pair_unpair] using hAux (Nat.unpair i).1 (Nat.unpair i).2
  | mu f hf =>
    intro i a
    rw [evaluates_mu]
    change (Evaluates p f (Nat.pair i a) 0 ∧
      ∀ j<a, ∃ n, 0<n ∧ Evaluates p f (Nat.pair i j) n) ↔
      a ∈ Nat.rfind (fun n => Part.map (fun m => decide (m=0)) (denote p f (Nat.pair i n)))
    constructor
    · rintro ⟨hz,hh⟩
      refine Nat.mem_rfind.mpr ⟨(Part.mem_map_iff _).mpr ⟨0,(hf _ _).mp hz,rfl⟩,fun {j} hj => ?_⟩
      obtain ⟨n,hn,h⟩ := hh j hj
      exact (Part.mem_map_iff _).mpr ⟨n,(hf _ _).mp h,decide_eq_false (Nat.ne_of_gt hn)⟩
    · intro h
      obtain ⟨h0,hPrev⟩ := Nat.mem_rfind.mp h
      obtain ⟨n,hn,hnEq⟩ := (Part.mem_map_iff _).mp h0
      have h0' : n=0 := of_decide_eq_true hnEq
      refine ⟨(hf _ _).mpr (h0' ▸ hn),fun j hj => ?_⟩
      obtain ⟨d,hd,hdNe⟩ := (Part.mem_map_iff _).mp (hPrev hj)
      have hNe : d≠0 := fun he => by subst d; contradiction
      exact ⟨d,Nat.pos_of_ne_zero hNe,(hf _ _).mpr hd⟩

/-- Exact agreement with the pinned oracle-computability calculus,
including partiality and unbounded minimization. The only permitted
oracle is the specified real p. -/
theorem recursiveIn_compile_exact (p : Baire) {f : ℕ →. ℕ} :
    Nat.RecursiveIn (oracleSet p) f ↔ ∃ c : Expr, ∀ i a, Evaluates p c i a ↔ a∈f i := by
  constructor
  · intro h
    obtain ⟨c,rfl⟩ := recursiveIn_denoted p h
    exact ⟨c,evaluates_denote p c⟩
  · rintro ⟨c,h⟩
    have heq : denote p c=f := funext fun i => Part.ext fun a => ((evaluates_denote p c i a).symm.trans (h i a))
    exact heq ▸ denote_recursiveIn p c

#print axioms recursiveIn_compile_exact
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic


-- exact source: IUCompactConflictOracleTaggedStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function

theorem evaluates_const_spec {p : Baire} {c : Expr} {i a : ℕ} (h : Evaluates p c i a)
    (b : ℕ) : Evaluates p c i b ↔ b=a :=
  ⟨fun h' => evaluates_unique h' h,fun he => he.symm ▸ h⟩

theorem comp_on {p : Baire} {a b : Expr} {i j k : ℕ} (h : Evaluates p b i j) :
    Evaluates p (.comp a b) i k ↔ Evaluates p a j k := by
  rw [evaluates_comp]
  constructor
  · rintro ⟨j',hj',hA⟩
    exact (evaluates_unique hj' h) ▸ hA
  · exact fun hA => ⟨j,h,hA⟩

def toPrimArgs : Expr :=
  .pair (.pair .left (.comp .left .right)) (.comp .right .right)

def fromPrimArgs : Expr :=
  .pair (.comp .left .left) (.pair (.comp .right .left) .right)

theorem toPrimArgs_eval (p : Baire) (k x n : ℕ) :
    Evaluates p toPrimArgs (Nat.pair k (Nat.pair x n)) (Nat.pair (Nat.pair k x) n) := by
  refine ⟨5,?_⟩
  simp [toPrimArgs,evalFuel]

theorem fromPrimArgs_eval (p : Baire) (k x n : ℕ) :
    Evaluates p fromPrimArgs (Nat.pair (Nat.pair k x) n) (Nat.pair k (Nat.pair x n)) := by
  refine ⟨5,?_⟩
  simp [fromPrimArgs,evalFuel]

theorem comp_feed (p : Baire) (a b : Expr) (k i v : ℕ) :
    Evaluates p (.comp a (.pair .left b)) (Nat.pair k i) v ↔
      ∃ z, Evaluates p b (Nat.pair k i) z ∧ Evaluates p a (Nat.pair k z) v := by
  have hL : Evaluates p .left (Nat.pair k i) k := ⟨1,by simp [evalFuel]⟩
  rw [evaluates_comp]
  simp only [evaluates_pair_iff,evaluates_const_spec hL]
  constructor
  · rintro ⟨_,⟨_,z,rfl,hb,rfl⟩,ha⟩
    exact ⟨z,hb,ha⟩
  · rintro ⟨z,hb,ha⟩
    exact ⟨_,⟨k,z,rfl,hb,rfl⟩,ha⟩

/-- Compile substitution of an oracle which depends on one common
numerical parameter. The parameter is threaded through pairing,
composition, primitive recursion, and minimization, and is never
silently introduced as a new real oracle. -/
def taggedOracle (o : Expr) : Expr → Expr
  | .zero => .zero
  | .succ => .comp .succ .right
  | .left => .comp .left .right
  | .right => .comp .right .right
  | .oracle => o
  | .pair a b => .pair (taggedOracle o a) (taggedOracle o b)
  | .comp a b => .comp (taggedOracle o a) (.pair .left (taggedOracle o b))
  | .prim a b => .comp (.prim (taggedOracle o a) (.comp (taggedOracle o b) fromPrimArgs)) toPrimArgs
  | .mu a => .mu (.comp (taggedOracle o a) fromPrimArgs)

theorem taggedOracle_exact (p r : Baire) (k : ℕ) (o : Expr)
    (ho : ∀ i, Evaluates p o (Nat.pair k i) (r i)) (c : Expr) :
    ∀ i a, Evaluates p (taggedOracle o c) (Nat.pair k i) a ↔ Evaluates r c i a := by
  induction c with
  | zero =>
    intro i a
    exact (evaluates_const_spec (show Evaluates p .zero (Nat.pair k i) 0 from ⟨1,rfl⟩) a).trans
      (evaluates_const_spec (show Evaluates r .zero i 0 from ⟨1,rfl⟩) a).symm
  | succ | left | right =>
    intro i a
    have hR : Evaluates p .right (Nat.pair k i) i := ⟨1,by simp [evalFuel]⟩
    simp only [taggedOracle,comp_on hR]
    exact (evaluates_const_spec (by exact ⟨1,rfl⟩) a).trans
      (evaluates_const_spec (by exact ⟨1,rfl⟩) a).symm
  | oracle =>
    intro i a
    exact (evaluates_const_spec (ho i) a).trans
      (evaluates_const_spec (show Evaluates r .oracle i (r i) from ⟨1,rfl⟩) a).symm
  | pair f g hf hg =>
    intro i a
    simp only [taggedOracle,evaluates_pair_iff,hf,hg]
  | comp f g hf hg =>
    intro i a
    rw [taggedOracle,comp_feed]
    exact (exists_congr fun z => and_congr (hg i z) (hf z a)).trans evaluates_comp.symm
  | prim f g hf hg =>
    intro i a
    let A := Expr.prim (taggedOracle o f) (.comp (taggedOracle o g) fromPrimArgs)
    have hLoop (x n z : ℕ) :
        Evaluates p A (Nat.pair (Nat.pair k x) n) z ↔ Evaluates r (.prim f g) (Nat.pair x n) z := by
      induction n generalizing z with
      | zero =>
        simpa only [A,evaluates_prim_zero] using hf x z
      | succ n ih =>
        simp only [A,evaluates_prim_succ]
        apply exists_congr
        intro y
        exact and_congr (ih y) ((comp_on (fromPrimArgs_eval p k x (Nat.pair n y))).trans (hg _ z))
    have h := comp_on (a:=A) (k:=a) (toPrimArgs_eval p k (Nat.unpair i).1 (Nat.unpair i).2)
    simpa only [taggedOracle,Nat.pair_unpair] using
      h.trans (hLoop (Nat.unpair i).1 (Nat.unpair i).2 a)
  | mu f hf =>
    intro i a
    simp only [taggedOracle,evaluates_mu]
    have h (j z : ℕ) :
        Evaluates p (.comp (taggedOracle o f) fromPrimArgs) (Nat.pair (Nat.pair k i) j) z ↔
          Evaluates r f (Nat.pair i j) z :=
      (comp_on (fromPrimArgs_eval p k i j)).trans (hf _ _)
    simp only [h]

#print axioms taggedOracle_exact
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic


-- exact source: IUCompactConflictOracleReindexStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function

/-- Exact closure under a primitive-recursive readdressing of the
oracle tape. No second oracle and no nonuniform extra real is
introduced. -/
theorem oracle_primitive_reindex (f : ℕ → ℕ) (hf : Nat.Primrec f) (c : Expr) :
    ∃ d : Expr, ∀ (p : Baire) i a,
      Evaluates p d i a ↔ Evaluates (p ∘ f) c i a := by
  obtain ⟨r,hr⟩ := primrec_compile hf
  let o := Expr.comp .oracle (.comp r .right)
  let s := Expr.pair .zero (.pair .left .right)
  refine ⟨.comp (taggedOracle o c) s,fun p i a => ?_⟩
  have ho (j : ℕ) : Evaluates p o (Nat.pair 0 j) ((p ∘ f) j) := by
    have hj : Evaluates p .right (Nat.pair 0 j) j := ⟨1,by simp [evalFuel]⟩
    have hf' : Evaluates p (.comp r .right) (Nat.pair 0 j) (f j) :=
      evaluates_comp.mpr ⟨j,hj,hr p j⟩
    exact evaluates_comp.mpr ⟨f j,hf',⟨1,rfl⟩⟩
  have hs : Evaluates p s i (Nat.pair 0 i) := ⟨4,by simp [s,evalFuel]⟩
  exact (comp_on hs).trans (taggedOracle_exact p (p ∘ f) 0 o ho c i a)

#print axioms oracle_primitive_reindex
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic


-- exact source: IUCompactConflictOracleArithmeticIndexStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function

def codeWord : Expr → List ℕ
  | .zero => [0]
  | .succ => [1]
  | .left => [2]
  | .right => [3]
  | .oracle => [4]
  | .pair a b => 5 :: (codeWord a ++ codeWord b)
  | .comp a b => 6 :: (codeWord a ++ codeWord b)
  | .prim a b => 7 :: (codeWord a ++ codeWord b)
  | .mu a => 8 :: codeWord a

def codeHeight : Expr → ℕ
  | .zero | .succ | .left | .right | .oracle => 1
  | .pair a b | .comp a b | .prim a b => max (codeHeight a) (codeHeight b)+1
  | .mu a => codeHeight a+1

theorem codeHeight_pos (c : Expr) : 0<codeHeight c := by cases c <;> simp [codeHeight]

theorem codeHeight_le_length (c : Expr) : codeHeight c≤(codeWord c).length := by
  induction c <;> simp only [codeHeight,codeWord,List.length_cons,List.length_nil,List.length_append]
  all_goals omega

def parse : ℕ → List ℕ → Option (Expr×List ℕ)
  | 0,_ | _,[] => none
  | N+1,k::xs =>
    let binary (f : Expr→Expr→Expr) :=
      (parse N xs).bind fun (a,ys) =>
        (parse N ys).map fun (b,zs) => (f a b,zs)
    match k with
    | 0 => some (.zero,xs)
    | 1 => some (.succ,xs)
    | 2 => some (.left,xs)
    | 3 => some (.right,xs)
    | 4 => some (.oracle,xs)
    | 5 => binary .pair
    | 6 => binary .comp
    | 7 => binary .prim
    | 8 => (parse N xs).map fun (a,ys) => (.mu a,ys)
    | _ => none

theorem parse_codeWord (c : Expr) (suffix : List ℕ) (N : ℕ) (h : codeHeight c≤N) :
    parse N (codeWord c ++ suffix)=some (c,suffix) := by
  induction c generalizing suffix N with
  | zero | succ | left | right | oracle =>
    cases N with
    | zero => simp [codeHeight] at h
    | succ N => rfl
  | pair a b iha ihb | comp a b iha ihb | prim a b iha ihb =>
    cases N with
    | zero => simp [codeHeight] at h
    | succ N =>
      have hA : codeHeight a≤N := by simp only [codeHeight] at h; omega
      have hB : codeHeight b≤N := by simp only [codeHeight] at h; omega
      simp only [codeWord,List.cons_append,List.append_assoc,parse,
        iha (codeWord b++suffix) N hA]
      change (parse N (codeWord b++suffix)).map _=_
      rw [ihb suffix N hB]
      rfl
  | mu a ih =>
    cases N with
    | zero => simp [codeHeight] at h
    | succ N =>
      have hA : codeHeight a≤N := by simpa only [codeHeight,Nat.succ_le_succ_iff] using h
      simp only [codeWord,List.cons_append,parse,ih suffix N hA]
      rfl

def exprIndex (c : Expr) : ℕ := Encodable.encode (codeWord c)

def exprAt (n : ℕ) : Expr :=
  let w := (Encodable.decode (α:=List ℕ) n).getD []
  match parse w.length w with
  | some (c,[]) => c
  | _ => .zero

@[simp] theorem exprAt_index (c : Expr) : exprAt (exprIndex c)=c := by
  have h := parse_codeWord c [] (codeWord c).length (codeHeight_le_length c)
  rw [List.append_nil] at h
  simp [exprAt,exprIndex,h]

#print axioms parse_codeWord
#print axioms exprAt_index
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic


-- exact source: IUCompactConflictNumericalProjectionStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.NumericalProjection
open Set Function
open ClosedLocalRead PairedSeparator OracleRegister

/-- Literal inverse for the six allowed instructions. Malformed natural
codes have a fixed total default. -/
def instructionAt : List ℕ → Instr
  | [0,r] => .halt r
  | [1,r,t] => .zero r t
  | [2,r,t] => .succ r t
  | [3,r,z,t] => .pred r z t
  | [4,d,r,t] => .copy d r t
  | [5,d,r,t] => .query d r t
  | _ => .halt 0

@[simp] theorem instructionAt_code (i : Instr) :
    instructionAt (instructionCode i)=i := by
  cases i <;> rfl

def programAt (n : ℕ) : Program :=
  (wordAt n).map fun j => instructionAt (wordAt j)

def programIndex (M : Program) : ℕ :=
  Encodable.encode (M.map fun i => Encodable.encode (instructionCode i))

@[simp] theorem programAt_index (M : Program) : programAt (programIndex M)=M := by
  simp [programAt,programIndex,wordAt,List.map_map,Function.comp_def]

def inputOracle (p : Baire) (n : ℕ) (z : Baire) : Baire
  | 0 => n
  | i+1 => if i%2=0 then p (i/2) else z (i/2)

def payload (w : Baire) : Baire := fun i => w (2*i)

def readInput (n : ℕ) : ℕ → Read ℕ
  | 0 => .pure n
  | i+1 => if i%2=0 then .input (i/2) Read.pure else .witness (2*(i/2)) Read.pure

@[simp] theorem readInput_exact (p w : Baire) (n i : ℕ) :
    (readInput n i).eval p w=inputOracle p n (payload w) i := by
  cases i with
  | zero => rfl
  | succ i =>
    by_cases h : i%2=0 <;> simp [readInput,inputOracle,payload,h,Read.eval]

def readStep (M : Program) (n : ℕ) (s : OracleRegister.State) : Read OracleRegister.State :=
  if s.2.2=0 then
    let I := M[s.1]?.getD (.halt 0)
    match I with
    | .query d r t =>
      (readInput n (s.2.1 r)).bind fun a => .pure (t,put d a s.2.1,0)
    | i => .pure (stepInstr (fun _ => 0) s i)
  else .pure s

@[simp] theorem readStep_exact (M : Program) (p w : Baire) (n : ℕ) (s : OracleRegister.State) :
    (readStep M n s).eval p w=step M (inputOracle p n (payload w)) s := by
  by_cases h : s.2.2=0
  · simp only [readStep,step,ite_eq_left h]
    cases M[s.1]?.getD (.halt 0) <;>
      simp only [Read.eval,Read.eval_bind,readInput_exact,stepInstr]
  · simp [readStep,step,h,Read.eval]

def readRun (M : Program) (n j : ℕ) : ℕ → Read OracleRegister.State
  | 0 => .pure (start j)
  | t+1 => (readRun M n j t).bind (readStep M n)

@[simp] theorem readRun_exact (M : Program) (p w : Baire) (n j t : ℕ) :
    (readRun M n j t).eval p w=run M (inputOracle p n (payload w)) j t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [readRun,Read.eval_bind,ih,readStep_exact,run]

def checkProgram (M : Program) (n j : ℕ) : Read Bool :=
  .witness (2*j+1) fun t => (readRun M n j t).bind fun s => .pure (decide (s.2.2=2))

def Accepts (p : Baire) (M : Program) (n : ℕ) : Prop :=
  ∃ z : Baire, ∀ j, ∃ t, answer M (inputOracle p n z) j t=2

def U (p : Baire) (i n : ℕ) : Prop := Accepts p (programAt i) n

def numericalFlags (M : Program) (n : ℕ) : Flags := testsFlags (checkProgram M n)

theorem numericalFlags_project (p : Baire) (M : Program) (n : ℕ) :
    p ∈ Projection (numericalFlags M n) ↔ Accepts p M n := by
  rw [numericalFlags,testsFlags_project]
  change (∃ w, ∀ j, (checkProgram M n j).eval p w=true) ↔ _
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨payload w,fun j => ⟨w (2*j+1),by
      simpa only [checkProgram,Read.eval,Read.eval_bind,readRun_exact,decide_eq_true_eq,answer] using hw j⟩⟩
  · rintro ⟨z,hz⟩
    choose t ht using hz
    let w : Baire := fun i => if i%2=0 then z (i/2) else t (i/2)
    have hP : payload w=z := by funext i; simp [payload,w]
    have hTime (j : ℕ) : w (2*j+1)=t j := by
      have hdiv : (2*j+1)/2=j := by omega
      simp [w,hdiv]
    refine ⟨w,fun j => ?_⟩
    simp only [checkProgram,Read.eval,Read.eval_bind,readRun_exact,hP,hTime,decide_eq_true_eq]
    exact ht j

def diagonalTree (p : Baire) (n : ℕ) : TreeCode :=
  fun w => numericalFlags (programAt n) n (prefixOf p w.length,w)

theorem diagonalTree_branches (p : Baire) (n : ℕ) :
    (∃ z, OnBranch (diagonalTree p n) z) ↔ U p n n := by
  rw [U,← numericalFlags_project p (programAt n) n]
  simp [OnBranch,diagonalTree,Projection,prefixOf]

/-- The actual universal numerical projection cannot list its own
opposite diagonal, even after fixing an arbitrary oracle real. -/
theorem no_index_for_diagonal_complement (p : Baire) :
    ¬ ∃ M : Program, ∀ n, Accepts p M n ↔ ¬ ∃ z, OnBranch (diagonalTree p n) z := by
  rintro ⟨M,hM⟩
  let i := programIndex M
  have hI : U p i i = Accepts p M i := by simp [U,i]
  have h : U p i i ↔ ¬ U p i i := by
    rw [hI]
    exact (hM i).trans (not_congr ((diagonalTree_branches p i).trans (Iff.of_eq hI)))
  have hn : ¬ U p i i := fun a => h.mp a a
  exact hn (h.mpr hn)

#print axioms diagonalTree_branches
#print axioms no_index_for_diagonal_complement
end InvariantsUniversality.CompactIncompatibility.TreeLower.NumericalProjection


-- exact source: IUCompactConflictOracleArithmeticUniversalStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function ClosedLocalRead PairedSeparator
open NumericalProjection
open scoped Classical

def exprTest (c : Expr) (n j : ℕ) : Read Bool :=
  .witness (2*j+1) fun t =>
    (evalRead (readInput n) t c j).bind fun a => .pure (decide (a=some 1))

def exprAccepts (p : Baire) (c : Expr) (n : ℕ) : Prop :=
  ∃ z, ∀ j, Evaluates (inputOracle p n z) c j 1

def exprFlags (c : Expr) (n : ℕ) : Flags := testsFlags (exprTest c n)

theorem exprFlags_project (p : Baire) (c : Expr) (n : ℕ) :
    p ∈ Projection (exprFlags c n) ↔ exprAccepts p c n := by
  rw [exprFlags,testsFlags_project]
  change (∃ w, ∀ j, (exprTest c n j).eval p w=true) ↔ _
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨payload w,fun j => ⟨w (2*j+1),?_⟩⟩
    simpa only [exprTest,Read.eval,Read.eval_bind,evalRead_exact,readInput_exact,decide_eq_true_eq] using hw j
  · rintro ⟨z,hz⟩
    choose t ht using hz
    let w : Baire := fun i => if i%2=0 then z (i/2) else t (i/2)
    have hP : payload w=z := by funext i; simp [payload,w]
    have hTime (j : ℕ) : w (2*j+1)=t j := by
      have hdiv : (2*j+1)/2=j := by omega
      simp [w,hdiv]
    refine ⟨w,fun j => ?_⟩
    simp only [exprTest,Read.eval,Read.eval_bind,evalRead_exact,readInput_exact,hP,hTime,decide_eq_true_eq]
    exact ht j

def exprUniversal (p : Baire) (i n : ℕ) : Prop := exprAccepts p (exprAt i) n

def exprDiagonalTree (p : Baire) (n : ℕ) : TreeCode :=
  fun w => exprFlags (exprAt n) n (prefixOf p w.length,w)

theorem exprDiagonalTree_exact (p : Baire) (n : ℕ) :
    (∃ z, OnBranch (exprDiagonalTree p n) z) ↔ exprUniversal p n n := by
  rw [exprUniversal,←exprFlags_project]
  simp [OnBranch,exprDiagonalTree,Projection,prefixOf]

theorem expr_no_opposite_diagonal (p : Baire) :
    ¬ ∃ c : Expr, ∀ n, exprAccepts p c n ↔ ¬ ∃ z, OnBranch (exprDiagonalTree p n) z := by
  rintro ⟨c,hc⟩
  let i := exprIndex c
  have hI : exprUniversal p i i = exprAccepts p c i := by simp [exprUniversal,i]
  have h : exprUniversal p i i ↔ ¬ exprUniversal p i i := by
    rw [hI]
    exact (hc i).trans (not_congr ((exprDiagonalTree_exact p i).trans (Iff.of_eq hI)))
  have hn : ¬ exprUniversal p i i := fun a => h.mp a a
  exact hn (h.mpr hn)

#print axioms exprFlags_project
#print axioms expr_no_opposite_diagonal
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic


-- exact source: IUCompactConflictOracleRealProjectionStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function NumericalProjection

def interleave (p x : Baire) : Baire :=
  fun j => if j%2=0 then p (j/2) else x (j/2)

def evenTape (w : Baire) : Baire := fun j => w (2*j)
def oddTape (w : Baire) : Baire := fun j => w (2*j+1)

@[simp] theorem evenTape_interleave (p x : Baire) : evenTape (interleave p x)=p := by
  funext j
  simp [evenTape,interleave]

@[simp] theorem oddTape_interleave (p x : Baire) : oddTape (interleave p x)=x := by
  funext j
  have hOdd : (2*j+1)%2≠0 := by omega
  have hDiv : (2*j+1)/2=j := by omega
  simp only [oddTape,interleave,ite_eq_right hOdd,hDiv]

def inputAddress (i : ℕ) : ℕ := 2*i+1
def witnessAddress (i : ℕ) : ℕ := 2*i+2

@[simp] theorem at_inputAddress (p w : Baire) (n i : ℕ) :
    inputOracle p n w (inputAddress i)=p i := by simp [inputAddress,inputOracle]

@[simp] theorem at_witnessAddress (p w : Baire) (n i : ℕ) :
    inputOracle p n w (witnessAddress i)=w i := by
  have hOdd : (2*i+1)%2≠0 := by omega
  have hDiv : (2*i+1)/2=i := by omega
  change inputOracle p n w ((2*i+1)+1)=_
  rw [inputOracle,ite_eq_right hOdd,hDiv]

def flattenProjectAddress (i : ℕ) : ℕ :=
  if i=0 then 0 else
  let j := i-1
  let k := j/2
  if j%2=0 then
    if k%2=0 then inputAddress (k/2)
    else witnessAddress (2*(k/2))
  else witnessAddress (2*k+1)

theorem flattenProjectAddress_primrec : Nat.Primrec flattenProjectAddress := by
  apply Primrec.nat_iff.mp
  let j (i : ℕ) := i-1
  let k (i : ℕ) := j i/2
  have hJ : Primrec j := Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
  have hK : Primrec k := Primrec.nat_div.comp hJ (Primrec.const 2)
  have hHalf : Primrec (fun i => k i/2) := Primrec.nat_div.comp hK (Primrec.const 2)
  have hInput : Primrec inputAddress := Primrec.nat_double_succ
  have hWitness : Primrec witnessAddress :=
    Primrec.nat_add.comp Primrec.nat_double (Primrec.const 2)
  have hZero : PrimrecPred (fun i : ℕ => i=0) :=
    (Primrec.eq : PrimrecRel (@Eq ℕ)).comp Primrec.id (Primrec.const 0)
  have hEven (g : ℕ→ℕ) (hG : Primrec g) : PrimrecPred (fun i => (g i)%2=0) :=
    (Primrec.eq : PrimrecRel (@Eq ℕ)).comp (Primrec.nat_mod.comp hG (Primrec.const 2)) (Primrec.const 0)
  exact Primrec.ite hZero (Primrec.const 0) (Primrec.ite (hEven j hJ)
    (Primrec.ite (hEven k hK) (hInput.comp hHalf) (hWitness.comp (Primrec.nat_double.comp hHalf)))
    (hWitness.comp (Primrec.nat_double_succ.comp hK)))

theorem flattenProjectAddress_exact (p w : Baire) (n : ℕ) :
    inputOracle p n w ∘ flattenProjectAddress =
      inputOracle (interleave p (evenTape w)) n (oddTape w) := by
  funext i
  cases i with
  | zero => rfl
  | succ j =>
    change inputOracle p n w (flattenProjectAddress (j+1)) =
      (if j%2=0 then interleave p (evenTape w) (j/2) else oddTape w (j/2))
    simp only [flattenProjectAddress,Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    by_cases h : j%2=0
    · simp only [ite_eq_left h,interleave]
      by_cases h' : (j/2)%2=0
      · simp only [ite_eq_left h',at_inputAddress]
      · simp only [ite_eq_right h',at_witnessAddress,evenTape]
    · simp only [ite_eq_right h,at_witnessAddress,oddTape]

/-- Actual same-oracle closure under a real existential quantifier.
The extra real is routed through one witness tape; the program
cannot add any extra free parameter to its oracle. -/
theorem exprAccepts_exists_real (c : Expr) :
    ∃ d : Expr, ∀ p n, exprAccepts p d n ↔ ∃ x, exprAccepts (interleave p x) c n := by
  obtain ⟨d,hd⟩ := oracle_primitive_reindex flattenProjectAddress flattenProjectAddress_primrec c
  refine ⟨d,fun p n => ?_⟩
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨evenTape w,oddTape w,fun j => ?_⟩
    have h := (hd (inputOracle p n w) j 1).mp (hw j)
    rwa [flattenProjectAddress_exact] at h
  · rintro ⟨x,z,hz⟩
    let w := interleave x z
    refine ⟨w,fun j => (hd (inputOracle p n w) j 1).mpr ?_⟩
    rw [flattenProjectAddress_exact]
    simpa only [w,evenTape_interleave,oddTape_interleave] using hz j

#print axioms flattenProjectAddress_primrec
#print axioms exprAccepts_exists_real
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic


-- exact source: IUCompactConflictOraclePrefixStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function NumericalProjection

/-- Reading the finite prefix of a tape not only has a closed certificate:
it is computed by one primitive recursor relative to the actual input
oracle. The encoded state is a genuine Lean-numbered finite word. -/
theorem encodedPrefix_program (f : ℕ→ℕ) (hf : Nat.Primrec f) :
    ∃ c : Expr, ∀ (p : Baire) (n : ℕ),
      Evaluates p c n (Encodable.encode (prefixOf (p ∘ f) n)) := by
  obtain ⟨adr,hadr⟩ := primrec_compile hf
  let app (i : ℕ) : ℕ :=
    Encodable.encode (((Encodable.decode (α:=List ℕ) (Nat.unpair i).1).getD []) ++ [(Nat.unpair i).2])
  have hDec : Primrec (fun i : ℕ =>
      (Encodable.decode (α:=List ℕ) (Nat.unpair i).1).getD []) :=
    Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair)) (Primrec.const [])
  have hSingleton : Primrec (fun i : ℕ => [(Nat.unpair i).2]) :=
    Primrec.list_cons.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const [])
  have hApp : Nat.Primrec app :=
    Primrec.nat_iff.mp (Primrec.encode.comp (Primrec.list_append.comp hDec hSingleton))
  obtain ⟨append,happend⟩ := primrec_compile hApp
  obtain ⟨nil,hnil⟩ := primrec_compile (Primrec.nat_iff.mp
    (Primrec.const (α:=ℕ) (Encodable.encode ([] : List ℕ))))
  let step := Expr.comp append
    (.pair (.comp .right .right) (.comp .oracle (.comp adr (.comp .left .right))))
  let iterate := Expr.prim nil step
  have hi (p : Baire) (n : ℕ) :
      Evaluates p iterate (Nat.pair 0 n) (Encodable.encode (prefixOf (p ∘ f) n)) := by
    induction n with
    | zero =>
      exact evaluates_prim_zero.mpr (hnil p 0)
    | succ n ih =>
      apply evaluates_prim_succ.mpr
      refine ⟨_,ih,?_⟩
      let state := Encodable.encode (prefixOf (p ∘ f) n)
      let i := Nat.pair 0 (Nat.pair n state)
      have hTail : Evaluates p .right i (Nat.pair n state) := ⟨1,by simp [i,evalFuel]⟩
      have hState : Evaluates p (.comp .right .right) i state :=
        evaluates_comp.mpr ⟨_,hTail,⟨1,by simp [evalFuel]⟩⟩
      have hIter : Evaluates p (.comp .left .right) i n :=
        evaluates_comp.mpr ⟨_,hTail,⟨1,by simp [evalFuel]⟩⟩
      have hDigit : Evaluates p (.comp .oracle (.comp adr (.comp .left .right))) i (p (f n)) :=
        evaluates_comp.mpr ⟨_,evaluates_comp.mpr ⟨_,hIter,hadr p n⟩,⟨1,rfl⟩⟩
      have h := evaluates_comp.mpr
        ⟨_,evaluates_pair p hState hDigit,happend p (Nat.pair state (p (f n)))⟩
      simpa only [i,step,app,Nat.unpair_pair,state,Encodable.encodek,Option.getD_some,
        PairedSeparator.prefixOf_succ,Function.comp_apply] using h
  have hId : Nat.Primrec (fun i=>Nat.pair 0 i) :=
    .pair .zero (Primrec.nat_iff.mp (Primrec.id : Primrec (id : ℕ→ℕ)))
  obtain ⟨pack,hpack⟩ := primrec_compile hId
  exact ⟨.comp iterate pack,fun p n => evaluates_comp.mpr ⟨_,hpack p n,hi p n⟩⟩

theorem inputAddress_primrec : Nat.Primrec inputAddress :=
  Primrec.nat_iff.mp Primrec.nat_double_succ

theorem witnessAddress_primrec : Nat.Primrec witnessAddress := by
  apply Primrec.nat_iff.mp
  exact Primrec.nat_add.comp Primrec.nat_double (Primrec.const 2)

theorem witness_prefix_program :
    ∃ c : Expr, ∀ (p z : Baire) (n j : ℕ),
      Evaluates (inputOracle p n z) c j (Encodable.encode (prefixOf z j)) := by
  obtain ⟨c,hc⟩ := encodedPrefix_program witnessAddress witnessAddress_primrec
  refine ⟨c,fun p z n j => ?_⟩
  have he : inputOracle p n z ∘ witnessAddress = z := by
    funext i
    exact at_witnessAddress p z n i
  simpa only [he] using hc (inputOracle p n z) j

#print axioms encodedPrefix_program
#print axioms witness_prefix_program
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

-- exact source: IUCompactConflictOracleReadCatalogStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function NumericalProjection ClosedLocalRead

/-- A fixed numerical table of finite transcripts. It depends on a
countable family of read trees, never on the variable real parameter
whose finitely many digits are supplied as coded arguments. -/
def readCatalog (F : ℕ→ℕ→Read Bool) : Baire := fun i =>
  let (n,i) := Nat.unpair i
  let (j,i) := Nat.unpair i
  let (u,v) := Nat.unpair i
  if (F n j).partial (wordAt u) (wordAt v) = some false then 0 else 1

theorem readCatalog_at (F : ℕ→ℕ→Read Bool) (n j : ℕ) (u v : List ℕ) :
    readCatalog F (Nat.pair n (Nat.pair j (Nat.pair (Encodable.encode u) (Encodable.encode v)))) =
      if (F n j).partial u v = some false then 0 else 1 := by
  simp [readCatalog,wordAt]

/-- One closed program recognizes every family certified by an actual
finite-read scheme, after installing its fixed finite-transcript table.
The program sees the original parameter and table on different tapes;
the existential witness tape is not free oracle advice. -/
theorem exprAccepts_of_readCatalog (readData readTable : ℕ→ℕ)
    (hd : Nat.Primrec readData) (ht : Nat.Primrec readTable) :
    ∃ c : Expr, ∀ (F : ℕ→ℕ→Read Bool) (u : Baire) (n : ℕ),
      u ∘ readTable = readCatalog F → (exprAccepts u c n ↔
        ∃ z : Baire, ∀ j, (F n j).eval (u ∘ readData) z=true) := by
  obtain ⟨pc,hpc⟩ := encodedPrefix_program (inputAddress ∘ readData) (@Nat.Primrec.comp inputAddress readData inputAddress_primrec hd)
  obtain ⟨zc,hzc⟩ := witness_prefix_program
  obtain ⟨adr,hadr⟩ := primrec_compile (@Nat.Primrec.comp inputAddress readTable inputAddress_primrec ht)
  let num := Expr.comp .oracle .zero
  let assemble := Expr.pair num (.pair .left (.pair (.comp pc .right) (.comp zc .right)))
  let c := Expr.comp .oracle (.comp adr assemble)
  refine ⟨c,fun F u n hu => exists_congr fun z => ?_⟩
  let P := inputOracle u n z
  let q := u ∘ readData
  have hp : P ∘ (inputAddress ∘ readData) = q := by
    funext i
    exact at_inputAddress u z n (readData i)
  have check (j m : ℕ) :
      Evaluates P c (Nat.pair j m) 1 ↔
        (F n j).partial (prefixOf q m) (prefixOf z m) ≠ some false := by
    have hr : Evaluates P .right (Nat.pair j m) m := ⟨1,by simp [evalFuel]⟩
    have hl : Evaluates P .left (Nat.pair j m) j := ⟨1,by simp [evalFuel]⟩
    have hn : Evaluates P num (Nat.pair j m) n :=
      evaluates_comp.mpr ⟨0,⟨1,rfl⟩,⟨1,rfl⟩⟩
    have h₁ : Evaluates P pc m (Encodable.encode (prefixOf q m)) := by
      simpa only [hp] using hpc P m
    have hc₁ := evaluates_comp.mpr ⟨m,hr,h₁⟩
    have hc₂ := evaluates_comp.mpr ⟨m,hr,hzc u z n m⟩
    let a := Nat.pair n (Nat.pair j (Nat.pair
      (Encodable.encode (prefixOf q m)) (Encodable.encode (prefixOf z m))))
    have hArgs : Evaluates P assemble (Nat.pair j m) a :=
      evaluates_pair P hn (evaluates_pair P hl (evaluates_pair P hc₁ hc₂))
    have hAddr : Evaluates P (.comp adr assemble) (Nat.pair j m) (inputAddress (readTable a)) :=
      evaluates_comp.mpr ⟨a,hArgs,hadr P a⟩
    have h := evaluates_comp.mpr ⟨inputAddress (readTable a),hAddr,
      show Evaluates P .oracle (inputAddress (readTable a)) (P (inputAddress (readTable a))) from ⟨1,rfl⟩⟩
    have h' : Evaluates P c (Nat.pair j m) (readCatalog F a) := by
      have he : P (inputAddress (readTable a)) = readCatalog F a :=
        (at_inputAddress u z n (readTable a)).trans (congrFun hu a)
      simpa only [c,he] using h
    rw [evaluates_const_spec h']
    simp only [a,readCatalog_at]
    by_cases H : (F n j).partial (prefixOf q m) (prefixOf z m) = some false <;> simp [H]
  change (∀ i, Evaluates P c i 1) ↔ (∀ j, (F n j).eval q z=true)
  constructor
  · intro h j
    obtain ⟨m,hm⟩ := (F n j).partial_eventually q z
    have hs := (check j m).mp (h (Nat.pair j m))
    rw [hm m le_rfl] at hs
    cases hV : (F n j).eval q z <;> simp_all
  · intro h i
    rw [← Nat.pair_unpair i]
    apply (check (Nat.unpair i).1 (Nat.unpair i).2).mpr
    intro hFalse
    have hh := (F n (Nat.unpair i).1).partial_correct q z (Nat.unpair i).2 false hFalse
    rw [h] at hh
    contradiction

#print axioms exprAccepts_of_readCatalog
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

-- exact source: IUCompactConflictOracleAnalyticCatalogStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function MeasureTheory NumericalProjection ClosedLocalRead

def oneDigit (witness : Bool) (j : ℕ) : Read ℕ :=
  if witness then .witness j .pure else .input j .pure

def readPrefix (witness : Bool) : ℕ → Read (List ℕ)
  | 0 => .pure []
  | n+1 => (readPrefix witness n).bind
      (fun u => (oneDigit witness n).bind (fun d => .pure (u++[d])))

theorem readPrefix_eval (witness : Bool) (p z : Baire) (n : ℕ) :
    (readPrefix witness n).eval p z = prefixOf (if witness then z else p) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readPrefix,Read.eval_bind,ih,Read.eval_bind,PairedSeparator.prefixOf_succ]
    cases witness <;> rfl

noncomputable def matchedWordTest (f : Baire→Baire) (j : ℕ) : Read Bool := by
  classical
  exact (readPrefix false j).bind (fun u => (readPrefix true j).bind fun v =>
    .pure (decide (∃ w : Baire, realizes v w ∧ realizes u (f w))))

theorem matchedWordTest_exact (f : Baire→Baire) (p z : Baire) (j : ℕ) :
    (matchedWordTest f j).eval p z = imageTree f p (prefixOf z j) := by
  classical
  simp only [matchedWordTest,Read.eval_bind,readPrefix_eval]
  unfold imageTree
  apply Bool.decide_congr
  change (∃ w : Baire, realizes (prefixOf z j) w ∧ realizes (prefixOf p j) (f w)) ↔
    (∃ w : Baire, realizes (prefixOf z j) w ∧
      ∀ i < (prefixOf z j).length, f w i=p i)
  simp only [prefixOf,List.length_ofFn]
  constructor
  · rintro ⟨w,hw,hf⟩
    exact ⟨w,hw,(realizes_prefix p (f w) j).mp hf⟩
  · rintro ⟨w,hw,hf⟩
    exact ⟨w,hw,(realizes_prefix p (f w) j).mpr hf⟩

theorem analytic_has_read_scheme {A : Set Baire} (hA : AnalyticSet A) :
    ∃ T : ℕ→Read Bool, ∀ p, p∈A ↔ ∃ z : Baire, ∀ j, (T j).eval p z=true := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f,hf,hRange⟩
  · refine ⟨fun _ => .pure false,fun p => ?_⟩
    simp [Read.eval]
  · refine ⟨matchedWordTest f,fun p => ?_⟩
    simpa only [matchedWordTest_exact,← hRange,OnBranch] using (imageTree_branch_iff f hf p).symm

/-- Boldface common-parameter compiler. All tests are on the entire
enriched parameter, including the fixed table tape. The catalog is
defined from the test family over arbitrary parameters, not from
thresholds evaluated at this eventual catalog. -/
theorem analytic_family_with_fixed_catalog (A : ℕ→Set Baire)
    (ha : ∀ n, AnalyticSet (A n)) :
    ∃ r : Baire, ∃ c : Expr, ∀ p n,
      exprAccepts (interleave p r) c n ↔ interleave p r ∈ A n := by
  choose F hF using fun n => analytic_has_read_scheme (ha n)
  let r := readCatalog F
  have hr : Nat.Primrec (fun j : ℕ => 2*j+1) :=
    Primrec.nat_iff.mp Primrec.nat_double_succ
  have hd : Nat.Primrec (id : ℕ→ℕ) :=
    Primrec.nat_iff.mp (Primrec.id : Primrec (id : ℕ→ℕ))
  obtain ⟨c,hc⟩ := exprAccepts_of_readCatalog id (fun j=>2*j+1) hd hr
  refine ⟨r,c,fun p n => ?_⟩
  have he : interleave p r ∘ (fun j=>2*j+1) = readCatalog F := oddTape_interleave p r
  exact (hc F (interleave p r) n he).trans ((hF n (interleave p r)).symm)

#print axioms analytic_has_read_scheme
#print axioms analytic_family_with_fixed_catalog
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

-- exact source: IUCompactConflictOracleNumberRelabelStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function NumericalProjection

/-- Rebind the actual first numeric input while preserving both real
tapes. This specializes a uniform program at a natural label, or
precomposes that label by a genuinely primitive recursive operation. -/
theorem exprAccepts_relabel (f : ℕ→ℕ) (hf : Nat.Primrec f) (c : Expr) :
    ∃ d : Expr, ∀ p n, exprAccepts p d n ↔ exprAccepts p c (f n) := by
  obtain ⟨a,ha⟩ := primrec_compile hf
  let choose0 (i : ℕ) : ℕ :=
    if (Nat.unpair i).1=0 then (Nat.unpair (Nat.unpair i).2).1 else (Nat.unpair (Nat.unpair i).2).2
  have hf0 : Primrec (fun i : ℕ => (Nat.unpair i).1) := Primrec.fst.comp Primrec.unpair
  have hs0 : Primrec (fun i : ℕ => (Nat.unpair i).2) := Primrec.snd.comp Primrec.unpair
  have hp0 : PrimrecPred (fun i : ℕ => (Nat.unpair i).1=0) :=
    (Primrec.eq : PrimrecRel (@Eq ℕ)).comp hf0 (Primrec.const 0)
  have hChoose : Nat.Primrec choose0 :=
    Primrec.nat_iff.mp (Primrec.ite hp0 (hf0.comp hs0) (hs0.comp hs0))
  obtain ⟨b,hb⟩ := primrec_compile hChoose
  let inputNum := Expr.comp a (.comp .oracle .zero)
  let inputAt := Expr.comp .oracle .right
  let replace := Expr.comp b (.pair .right (.pair inputNum inputAt))
  let tag0 (i : ℕ) : ℕ := Nat.pair 0 i
  have hid : Nat.Primrec (id : ℕ→ℕ) :=
    Primrec.nat_iff.mp (Primrec.id : Primrec (id : ℕ→ℕ))
  obtain ⟨pack,hpack⟩ := primrec_compile
    (show Nat.Primrec tag0 from Nat.Primrec.pair .zero hid)
  let d := Expr.comp (taggedOracle replace c) pack
  have hOracle (p z : Baire) (n i : ℕ) :
      Evaluates (inputOracle p n z) replace (Nat.pair 0 i) (inputOracle p (f n) z i) := by
    let P := inputOracle p n z
    have hR : Evaluates P .right (Nat.pair 0 i) i := ⟨1,by simp [evalFuel]⟩
    have hN : Evaluates P (.comp .oracle .zero) (Nat.pair 0 i) n :=
      evaluates_comp.mpr ⟨0,⟨1,rfl⟩,⟨1,rfl⟩⟩
    have hF : Evaluates P inputNum (Nat.pair 0 i) (f n) :=
      evaluates_comp.mpr ⟨n,hN,ha P n⟩
    have hD : Evaluates P inputAt (Nat.pair 0 i) (P i) :=
      evaluates_comp.mpr ⟨i,hR,⟨1,rfl⟩⟩
    have hS := evaluates_comp.mpr
      ⟨_,evaluates_pair P hR (evaluates_pair P hF hD),hb P (Nat.pair i (Nat.pair (f n) (P i)))⟩
    cases i <;> simpa only [replace,choose0,Nat.unpair_pair,P,inputOracle,Nat.succ_ne_zero,
      ite_true,ite_false] using hS
  refine ⟨d,fun p n => exists_congr fun z => forall_congr' fun j => ?_⟩
  exact (comp_on (hpack (inputOracle p n z) j)).trans
    (taggedOracle_exact _ _ 0 replace (hOracle p z n) c j 1)

#print axioms exprAccepts_relabel
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

-- exact source: IUCompactConflictOracleRoutedCatalogStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function MeasureTheory NumericalProjection ClosedLocalRead

/-- The single fixed auxiliary catalog can be reread at any verified
primitive-recursive address map. In particular, adding a live argument
or a witness later never installs a different catalog. The family is
tested on the whole oracle, not just its free data tape. -/
theorem analytic_family_with_routed_catalog (A : ℕ→Set Baire)
    (hA : ∀ n, AnalyticSet (A n)) :
    ∃ r : Baire, ∀ route : ℕ→ℕ, Nat.Primrec route →
      ∃ c : Expr, ∀ (u : Baire) (n : ℕ), u ∘ route = r →
        (exprAccepts u c n ↔ u∈A n) := by
  choose F hF using fun n => analytic_has_read_scheme (hA n)
  have hi : Nat.Primrec (id : ℕ→ℕ) :=
    Primrec.nat_iff.mp (Primrec.id : Primrec (id : ℕ→ℕ))
  refine ⟨readCatalog F,fun route hr => ?_⟩
  obtain ⟨c,hc⟩ := exprAccepts_of_readCatalog id route hi hr
  exact ⟨c,fun u n hu => (hc F u n hu).trans (hF n u).symm⟩

/-- Compiled single sign from the same family and catalog, choosing
only the natural family index after the catalog has been fixed. -/
theorem analytic_family_with_routed_zero_catalog (A : ℕ→Set Baire)
    (hA : ∀ n, AnalyticSet (A n)) :
    ∃ r : Baire, ∀ route : ℕ→ℕ, Nat.Primrec route →
      ∀ n : ℕ, ∃ c : Expr, ∀ u : Baire, u ∘ route = r →
        (exprAccepts u c 0 ↔ u∈A n) := by
  obtain ⟨r,hr⟩ := analytic_family_with_routed_catalog A hA
  refine ⟨r,fun route hRoute n => ?_⟩
  obtain ⟨c,hc⟩ := hr route hRoute
  have hConst : Nat.Primrec (fun _=>n) := Primrec.nat_iff.mp (Primrec.const (α:=ℕ) n)
  obtain ⟨d,hd⟩ := exprAccepts_relabel (fun _ => n) hConst c
  exact ⟨d,fun u hu => (hd u 0).trans (hc u n hu)⟩

#print axioms analytic_family_with_routed_catalog
#print axioms analytic_family_with_routed_zero_catalog
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

-- exact source: IUCompactConflictArithmeticSignedBankStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function MeasureTheory ClosedLocalRead
open PairedSeparator (Flags Projection numericSeparator sepDecode sepBasic numericSeparates_disjoint)
open scoped Classical

def padWord (u : List ℕ) : Baire := fun i => u[i]?.getD 0

def fixedExprFlags (p : Baire) (c : Expr) (n : ℕ) : Flags := fun w =>
  exprFlags c n (prefixOf (interleave p (padWord w.1)) w.1.length,w.2)

theorem interleave_fixedPrefix (p x : Baire) (m : ℕ) :
    prefixOf (interleave p (padWord (prefixOf x m))) m =
      prefixOf (interleave p x) m := by
  unfold prefixOf
  congr 1
  funext i
  by_cases hi : (i:ℕ)%2=0
  · simp only [interleave,ite_eq_left hi]
  · have hL : (i:ℕ)/2 < m := lt_of_le_of_lt (Nat.div_le_self _ _) i.isLt
    simp only [interleave,ite_eq_right hi,padWord]
    change (prefixOf x m)[(i:ℕ)/2]?.getD 0=x ((i:ℕ)/2)
    rw [prefixOf_getElem?_eq hL]
    rfl

theorem fixedExprFlags_exact (p : Baire) (c : Expr) (n : ℕ) :
    Projection (fixedExprFlags p c n) = {x | exprAccepts (interleave p x) c n} := by
  ext x
  rw [Set.mem_ofPred_eq,← exprFlags_project (interleave p x) c n]
  change (∃ z : Baire, ∀ m, exprFlags c n
    (prefixOf (interleave p (padWord (prefixOf x m))) (prefixOf x m).length,prefixOf z m)=true) ↔
    (∃ z : Baire, ∀ m, exprFlags c n (prefixOf (interleave p x) m,prefixOf z m)=true)
  have hLen (m : ℕ) : (prefixOf x m).length = m := by simp [prefixOf]
  simp only [hLen,interleave_fixedPrefix]

theorem fixedExprFlags_continuous (c : Expr) (n : ℕ) :
    Continuous (fun p : Baire => fixedExprFlags p c n) := by
  apply continuous_pi
  intro w
  let R (g : Fin w.1.length → ℕ) : Bool := exprFlags c n (List.ofFn g,w.2)
  have h : Continuous (fun p : Baire => fun i : Fin w.1.length => interleave p (padWord w.1) i) := by
    apply continuous_pi
    intro i
    by_cases h : (i:ℕ)%2=0
    · simp only [interleave,ite_eq_left h]
      exact continuous_apply _
    · simp only [interleave,ite_eq_right h]
      exact continuous_const
  exact (continuous_of_discreteTopology (f:=R)).comp h

/-- One Borel raw-code bank for the actual arithmetic analytic
presentations. A pair of programs supplies both signs, so the bank
must not separately decide what pairs are exhaustive. -/
def arithmeticSignedBank (b : ℕ) (p : Baire) : NatSyntax :=
  numericSeparator
    (fixedExprFlags p (exprAt (Nat.unpair b).1) 0,
      fixedExprFlags p (exprAt (Nat.unpair b).2) 0)

theorem arithmeticSignedBank_borel (b : ℕ) : Measurable (arithmeticSignedBank b) :=
  PairedSeparator.numericSeparator_continuous.measurable.comp
    ((fixedExprFlags_continuous _ _).measurable.prodMk
      (fixedExprFlags_continuous _ _).measurable)

theorem arithmeticSignedBank_exact (a b : Expr) :
    ∃ i : ℕ, ∀ p : Baire,
      {x | exprAccepts (interleave p x) b 0} =
        {x | exprAccepts (interleave p x) a 0}ᶜ →
      ∃ hv : rawValid (interpretTags sepDecode (arithmeticSignedBank i p)),
        decodeRoot sepBasic (interpretTags sepDecode (arithmeticSignedBank i p)) hv =
          {x | exprAccepts (interleave p x) a 0} := by
  refine ⟨Nat.pair (exprIndex a) (exprIndex b),fun p h => ?_⟩
  let T := fixedExprFlags p a 0
  let S := fixedExprFlags p b 0
  have hs : Projection S=(Projection T)ᶜ := by
    simpa only [S,T,fixedExprFlags_exact] using h
  have hDis : Disjoint (Projection T) (Projection S) := by
    rw [hs]
    exact disjoint_compl_right
  have hCode : arithmeticSignedBank (Nat.pair (exprIndex a) (exprIndex b)) p =
      numericSeparator (T,S) := by
    simp only [arithmeticSignedBank,Nat.unpair_pair,exprAt_index,T,S]
  obtain ⟨hv,hsub,hopp⟩ := numericSeparates_disjoint (T,S) hDis
  rw [hCode,← fixedExprFlags_exact]
  refine ⟨hv,hsub.antisymm ?_ |>.symm⟩
  intro x hx
  by_contra h'
  exact (Set.disjoint_left.mp hopp) (hs.symm ▸ h') hx

#print axioms arithmeticSignedBank_borel
#print axioms arithmeticSignedBank_exact
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

-- exact source: IUCompactConflictArithmeticSignedDigitBankStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function MeasureTheory PairedSeparator
open scoped Classical

instance : Countable SepAtom :=
  Function.Injective.countable (f:=fun a => sepEncode (.inl a)) (by
    intro a b h
    have h' := congrArg sepDecode h
    simpa only [sepDecode_encode,Sum.inl.injEq] using h')

/-- Completeness of the explicit numeric reader bank for all single-real
digit graphs that have two literal signed arithmetic presentations
relative to the same parameter. The conclusion is for the actual raw
numeric evaluator and its uniqueness and totality guards. -/
theorem arithmeticSignedDigitBank_exact (a b : Expr) :
    ∃ n, ∀ (p : Baire) (z : Baire),
      {x | exprAccepts (interleave p x) b 0} =
        {x | exprAccepts (interleave p x) a 0}ᶜ →
      (∀ k d, exprAccepts (interleave p (digitPoint (k,d))) a 0 ↔ z k=d) →
      arithmeticSignedBank n p ∉ InvalidDigitReader sepDecode digitBasic ∧
        (arithmeticSignedBank n p,z) ∈ ReadGraph sepDecode digitBasic := by
  obtain ⟨n,hn⟩ := arithmeticSignedBank_exact a b
  refine ⟨n,?_⟩
  intro p z hC hD
  obtain ⟨hv,hEq⟩ := hn p hC
  have he' : decodeRoot digitBasic (interpretTags sepDecode (arithmeticSignedBank n p)) hv =
      digitPoint ⁻¹' {x | exprAccepts (interleave p x) a 0} :=
    (raw_decode_preimage sepBasic digitPoint hv).trans (congrArg (digitPoint ⁻¹' ·) hEq)
  have hpos (k d : ℕ) : (arithmeticSignedBank n p,k,d) ∈ ReadSign sepDecode digitBasic true ↔ z k=d := by
    refine (truthPositive_iff digitBasic hv (k,d)).trans ?_
    change (k,d) ∈ decodeRoot digitBasic (interpretTags sepDecode (arithmeticSignedBank n p)) hv ↔ _
    rw [he']
    exact hD k d
  have hneg (k d : ℕ) : (arithmeticSignedBank n p,k,d) ∈ ReadSign sepDecode digitBasic false ↔ z k≠d := by
    refine (truthNegative_iff digitBasic hv (k,d)).trans (not_congr ?_)
    change (k,d) ∈ decodeRoot digitBasic (interpretTags sepDecode (arithmeticSignedBank n p)) hv ↔ _
    rw [he']
    exact hD k d
  refine ⟨?_,fun k => (hpos k (z k)).mpr rfl⟩
  rintro (h | ⟨k,d,e,hd,hkd,hke⟩ | ⟨k,h⟩)
  · exact h hv
  · exact hd (((hpos k d).mp hkd).symm.trans ((hpos k e).mp hke))
  · exact ((hneg k (z k)).mp (h (z k))) rfl


#print axioms arithmeticSignedDigitBank_exact
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

-- exact source: IUCompactConflictCompactBranchesStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory TopologicalSpace
open scoped Classical

def branches (T : TreeCode) : Set Baire := {x | OnBranch T x}

def FiniteBranching (T : TreeCode) : Prop :=
  ∀ p : List ℕ, {i : ℕ | T (p++[i])=true}.Finite

def level (T : TreeCode) (n : ℕ) : Set (List ℕ) :=
  {p | p.length=n ∧ T p=true}

theorem prefixClosed_take {T : TreeCode} (h : PrefixClosed T) (p : List ℕ) (n : ℕ)
    (hp : T p=true) : T (p.take n)=true :=
  h (p.take n) (p.drop n) (by rwa [List.take_append_drop])

theorem level_finite {T : TreeCode} (hp : PrefixClosed T) (hf : FiniteBranching T) :
    ∀ n, (level T n).Finite := by
  intro n
  induction n with
  | zero =>
    refine (finite_singleton []).subset ?_
    exact fun p h => List.length_eq_zero_iff.mp h.1
  | succ n ih =>
    refine (Set.Finite.biUnion ih fun p _ =>
      (hf p).image (fun i => p ++ [i])).subset ?_
    intro p h
    have hl : p.length=n+1 := h.1
    have hix : n < p.length := by omega
    have heq : p.take n ++ [p[n]'hix] = p := by
      rw [← List.take_succ_eq_append_getElem hix]
      exact List.take_of_length_le (by omega)
    exact mem_iUnion₂.mpr ⟨p.take n,⟨by simp [hl],prefixClosed_take hp _ _ h.2⟩,
      p[n]'hix,by change T (p.take n ++ [p[n]'hix])=true; rw [heq]; exact h.2,heq⟩

def digitSet (T : TreeCode) (n : ℕ) : Set ℕ :=
  (fun p : List ℕ => (p[n]?).getD 0) '' level T (n+1)

theorem digitSet_finite {T : TreeCode} (hp : PrefixClosed T) (hf : FiniteBranching T) (n : ℕ) :
    (digitSet T n).Finite := (level_finite hp hf _).image _

theorem prefixOf_getElem (x : Baire) {n i : ℕ} (h : i < (prefixOf x n).length) :
    (prefixOf x n)[i]'h = x i := by simp [prefixOf]

theorem OnBranch.digitMem {T : TreeCode} {x : Baire} (hx : OnBranch T x) (i : ℕ) :
    x i ∈ digitSet T i := by
  refine ⟨prefixOf x (i+1),⟨by simp [prefixOf],hx _⟩,?_⟩
  change ((prefixOf x (i+1))[i]?).getD 0 = x i
  rw [List.getElem?_eq_getElem (by simp [prefixOf]),Option.getD_some,prefixOf_getElem]

theorem prefixOf_borel_clopen (n : ℕ) (A : Set (List ℕ)) :
    IsClopen ((prefixOf · n) ⁻¹' A : Set Baire) := by
  let : TopologicalSpace (List ℕ) := ⊥
  let : DiscreteTopology (List ℕ) := ⟨rfl⟩
  have h : Continuous (prefixOf · n : Baire → List ℕ) := by
    apply continuous_def.mpr
    intro s _
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    refine Filter.mem_of_superset ((PiNat.isOpen_cylinder (fun _ => ℕ) x n).mem_nhds
      (PiNat.self_mem_cylinder x n)) ?_
    intro y hy
    have e : prefixOf y n = prefixOf x n :=
      congrArg List.ofFn (funext fun i : Fin n => PiNat.mem_cylinder_iff.mp hy i i.isLt)
    change prefixOf y n ∈ s
    rw [e]
    exact hx
  exact ⟨(isClosed_discrete _).preimage h,(isOpen_discrete _).preimage h⟩

theorem branches_closed (T : TreeCode) : IsClosed (branches T) := by
  have he : branches T = ⋂ n, (prefixOf · n) ⁻¹' {p | T p=true} := by ext x; simp [branches,OnBranch]
  rw [he]
  exact isClosed_iInter fun n => (prefixOf_borel_clopen n _).isClosed

/-- The actual branch set of a finitely branching prefix-closed tree is
compact, with no extra nonemptiness or pruning requirement. -/
theorem branches_compact {T : TreeCode} (hp : PrefixClosed T) (hf : FiniteBranching T) :
    IsCompact (branches T) := by
  let D := fun n => ↥(digitSet T n)
  have : ∀ n, Finite (D n) := fun n => (digitSet_finite hp hf n).to_subtype
  let F (x : ∀ n, D n) : Baire := fun n => (x n).val
  have hF : Continuous F := continuous_pi fun n => continuous_subtype_val.comp (continuous_apply n)
  have he : F '' (F ⁻¹' branches T) = branches T := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩; exact hx
    · intro x hx
      exact ⟨fun n => ⟨x n, OnBranch.digitMem hx n⟩,hx,rfl⟩
  rw [← he]
  exact ((branches_closed T).preimage hF).isCompact.image hF

theorem branch_iff_nodes_all_levels {T : TreeCode} (hp : PrefixClosed T) (hf : FiniteBranching T) :
    (branches T).Nonempty ↔ ∀ n, (level T n).Nonempty := by
  constructor
  · rintro ⟨x,hx⟩ n
    exact ⟨prefixOf x n,by simp [level,prefixOf,(show T (List.ofFn (fun i : Fin n => x i))=true from hx n)]⟩
  · intro h
    let D := fun n => ↥(digitSet T n)
    have : ∀ n, Finite (D n) := fun n => (digitSet_finite hp hf n).to_subtype
    have hD (n : ℕ) : Nonempty (D n) := by
      obtain ⟨p,hp⟩ := h (n+1)
      exact ⟨⟨(p[n]?).getD 0,⟨p,hp,rfl⟩⟩⟩
    let d (n : ℕ) : D n := Classical.choice (hD n)
    let F (x : ∀ n, D n) : Baire := fun n => (x n).val
    have hF : Continuous F := continuous_pi fun n => continuous_subtype_val.comp (continuous_apply n)
    let S (n : ℕ) : Set (∀ n, D n) := F ⁻¹' ((prefixOf · n) ⁻¹' {p | T p=true})
    have hSn : ∀ n, (S n).Nonempty := by
      intro n
      obtain ⟨p,hpl,hpT⟩ := h n
      have hPi (i : ℕ) (hi : i<p.length) : p[i]'hi ∈ digitSet T i := by
        refine ⟨p.take (i+1),⟨by simp [Nat.min_eq_left hi],prefixClosed_take hp _ _ hpT⟩,?_⟩
        change ((p.take (i+1))[i]?).getD 0 = p[i]'hi
        rw [List.getElem?_take_of_lt (by omega),List.getElem?_eq_getElem hi,Option.getD_some]
      let a (i : ℕ) : D i := if hi : i<p.length then ⟨p[i]'hi,hPi i hi⟩ else d i
      have hpA : prefixOf (F a) n = p := by
        apply List.ext_getElem
        · simp [prefixOf,hpl]
        · intro i hi hi'
          rw [prefixOf_getElem (F a) hi]
          change (a i).val = p[i]'hi'
          simp [a,hi']
      exact ⟨a,by change T (prefixOf (F a) n)=true; rwa [hpA]⟩
    have hs : ∀ n, IsClosed (S n) :=
      fun n => (prefixOf_borel_clopen n _).isClosed.preimage hF
    have hMon (n : ℕ) : S (n+1) ⊆ S n := by
      intro x hx
      change T (prefixOf (F x) (n+1))=true at hx
      change T (prefixOf (F x) n)=true
      rw [PairedSeparator.prefixOf_succ] at hx
      exact hp _ _ hx
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S hMon hSn (hs 0).isCompact hs
    exact ⟨F x,fun n => mem_iInter.mp hx n⟩

/-- A literally common branch is equivalent to having a common node at
every level. Thus the printed finite incompatibility test is an exact
existential level, even if any of the columns is empty. -/
theorem tree_intersection_empty_iff_missing_level {J : Type*} [Nonempty J]
    (T : J → TreeCode) (hp : ∀ j, PrefixClosed (T j)) (hf : ∀ j, FiniteBranching (T j)) :
    ¬ (⋂ j, branches (T j)).Nonempty ↔
      ∃ n : ℕ, ¬ (⋂ j, level (T j) n).Nonempty := by
  classical
  let S : TreeCode := fun p => decide (∀ j, T j p=true)
  have hSp : PrefixClosed S := by
    intro p q h
    have hs : ∀ j, T j (p++q)=true := of_decide_eq_true h
    exact decide_eq_true (fun j => hp j p q (hs j))
  inhabit J
  have hSf : FiniteBranching S := fun p => (hf default p).subset
    (fun i hi => (of_decide_eq_true hi) default)
  have hB : branches S = ⋂ j, branches (T j) := by
    ext x
    simp only [branches,OnBranch,S,mem_ofPred_eq,mem_iInter,decide_eq_true_eq]
    exact forall_comm
  have hL (n : ℕ) : level S n = ⋂ j, level (T j) n := by
    ext x
    simp [level,S,forall_and]
  have h := not_congr (branch_iff_nodes_all_levels hSp hSf)
  rw [hB] at h
  simpa only [hL,not_forall] using h

#print axioms branches_compact
#print axioms tree_intersection_empty_iff_missing_level
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictTreeValidityStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory TopologicalSpace
open scoped Classical

def SyntacticallyPruned (T : TreeCode) : Prop :=
  ∀ p, T p=true → ∃ i : ℕ, T (p++[i])=true

def GoodCompactTree (T : TreeCode) : Prop :=
  PrefixClosed T ∧ FiniteBranching T ∧ SyntacticallyPruned T

theorem finitelyBranching_iff_bounded (T : TreeCode) :
    FiniteBranching T ↔ ∀ p : List ℕ, ∃ M : ℕ, ∀ i ≥ M, T (p++[i]) ≠ true := by
  constructor
  · intro h p
    obtain ⟨M,hM⟩ := (h p).bddAbove
    exact ⟨M+1,fun i hi ht => (show ¬ i ≤ M by omega) (hM ht)⟩
  · rintro h p
    obtain ⟨M,hM⟩ := h p
    exact (finite_lt_nat M).subset (fun i hi => lt_of_not_ge fun hh => hM i hh hi)

theorem goodCompactTree_borel : MeasurableSet {T : TreeCode | GoodCompactTree T} := by
  rw [show {T : TreeCode | GoodCompactTree T} =
    (⋂ p : List ℕ, ⋂ q : List ℕ, {T : TreeCode | T (p++q)=true → T p=true}) ∩
    (⋂ p : List ℕ, ⋃ M : ℕ, ⋂ i : ℕ, ⋂ (_ : M ≤ i), {T : TreeCode | T (p++[i])≠true}) ∩
    (⋂ p : List ℕ, ({T : TreeCode | T p=true}ᶜ ∪ ⋃ i : ℕ, {T : TreeCode | T (p++[i])=true}))
    by ext T; simp [GoodCompactTree,PrefixClosed,finitelyBranching_iff_bounded,
       SyntacticallyPruned,imp_iff_not_or,and_assoc]]
  have bit (p : List ℕ) : MeasurableSet {T : TreeCode | T p=true} := by
    change MeasurableSet ((fun T : TreeCode => T p) ⁻¹' ({true}:Set Bool))
    exact (measurable_pi_apply p) (measurableSet_singleton true)
  refine ((MeasurableSet.iInter fun p => MeasurableSet.iInter fun q =>
    measurable_implication (bit (p++q)) (bit p)).inter ?_).inter ?_
  · exact MeasurableSet.iInter fun p => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (bit (p++[i])).compl
  · exact MeasurableSet.iInter fun p => (bit p).compl.union (MeasurableSet.iUnion fun i => bit (p++[i]))

theorem branch_joint_closed :
    IsClosed {r : TreeCode × Baire | r.2 ∈ branches r.1} := by
  let : TopologicalSpace (List ℕ) := ⊥
  let : DiscreteTopology (List ℕ) := ⟨rfl⟩
  have hP (n : ℕ) : Continuous (prefixOf · n : Baire → List ℕ) :=
    continuous_def.mpr (fun U _ => (prefixOf_borel_clopen n U).isOpen)
  have hc (n : ℕ) : Continuous (fun r : TreeCode × Baire => r.1 (prefixOf r.2 n)) :=
    OracleRegister.continuous_discrete_dispatch ((hP n).comp continuous_snd)
      (fun w => (continuous_apply w).comp continuous_fst)
  rw [show {r : TreeCode × Baire | r.2 ∈ branches r.1} =
    ⋂ n : ℕ, (fun r : TreeCode × Baire => r.1 (prefixOf r.2 n)) ⁻¹' ({true}:Set Bool)
    by ext r; simp [branches,OnBranch]]
  exact isClosed_iInter fun n => (isClosed_singleton (x:=true)).preimage (hc n)

theorem tree_level_empty_test_closed {J : Type*} [Finite J] [Nonempty J] (n : ℕ) :
    IsClosed {A : J → TreeCode | ¬ (⋂ j, level (A j) n).Nonempty} := by
  have hEq : {A : J → TreeCode | ¬ (⋂ j, level (A j) n).Nonempty} =
    ⋂ p : List ℕ, (if p.length=n then ⋃ j : J, {A : J → TreeCode | A j p≠true} else univ) := by
    ext A
    simp only [mem_ofPred_eq,Set.Nonempty,mem_iInter,not_exists]
    constructor
    · intro h p
      by_cases hn : p.length=n
      · rw [ite_eq_left hn]
        by_contra! hbad
        simp only [mem_iUnion,mem_ofPred_eq,not_exists,not_not] at hbad
        exact h p (fun j => ⟨hn,hbad j⟩)
      · rw [ite_eq_right hn]; trivial
    · intro h p hp
      by_cases hn : p.length=n
      · obtain ⟨j,hj⟩ := mem_iUnion.mp (by simpa only [ite_eq_left hn] using h p)
        exact hj (hp j).2
      · exact hn (hp (Classical.choice (inferInstance : Nonempty J))).1
  rw [hEq]
  apply isClosed_iInter
  intro p
  split
  · apply isClosed_iUnion_of_finite
    intro j
    have hc : Continuous (fun A : J → TreeCode => A j p) :=
      (continuous_apply p).comp (continuous_apply j)
    exact ((isOpen_discrete ({true}:Set Bool)).preimage hc).isClosed_compl
  · exact isClosed_univ

#print axioms goodCompactTree_borel
#print axioms branch_joint_closed
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictIndependentRemainderStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function Filter MeasureTheory
open InvariantsUniversality.HKLColoring (analytic_inter analytic_prod)
open scoped Topology Classical


theorem analytic_measurable_preimage {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hfm : Measurable f) {S : Set Y} (hS : AnalyticSet S) :
    AnalyticSet (f ⁻¹' S) := by
  let G := {z : X × Y | f z.1 = z.2}
  have hG : MeasurableSet G := measurableSet_eq_fun (hfm.comp measurable_fst) measurable_snd
  have he : f ⁻¹' S = Prod.fst '' (G ∩ ((univ : Set X) ×ˢ S)) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x,f x),⟨rfl,mem_univ _,hx⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨hz,_,hy⟩,rfl⟩
      change f x ∈ S
      have heq : f x = y := hz
      rwa [heq]
  rw [he]
  exact (analytic_inter hG.analyticSet (analytic_prod MeasurableSet.univ.analyticSet hS)).image_of_continuous continuous_fst

section
variable {A : Type u} {P : Type v} {X : Type w}
    (d : ℕ → A ⊕ Bool) (B : A → Set X) (code : ℕ → P → NatSyntax)
    (H : Set (P × (ℕ → X)))

def BadSource (n : ℕ) : Set P :=
  {p | ¬ rawValid (interpretTags d (code n p)) ∨
    ∃ s : ℕ → X, (p,s) ∈ H ∧ ∀ i, Signed d B true (code n p) (s i)}

def Remaining : Set (P × X) :=
  {p | ∀ n, p.1 ∈ BadSource d B code H n ∨ Signed d B false (code n p.1) p.2}

noncomputable def independentCell (n : ℕ) (p : P) : Set X :=
  if hc : rawValid (interpretTags d (code n p)) then
    if ∃ s : ℕ → X, (p,s) ∈ H ∧ ∀ i, s i ∈ decodeAt B (interpretTags d (code n p)) [] hc then
      ∅
    else decodeAt B (interpretTags d (code n p)) [] hc
  else ∅

theorem remaining_iff (p : P) (x : X) :
    (p,x) ∈ Remaining d B code H ↔ ∀ n, x ∉ independentCell d B code H n p := by
  change (∀ n, p ∈ BadSource d B code H n ∨ Signed d B false (code n p) x) ↔ _
  apply forall_congr'
  intro n
  by_cases hc : rawValid (interpretTags d (code n p))
  · have he : p ∈ BadSource d B code H n ↔
        ∃ s : ℕ → X, (p,s) ∈ H ∧ ∀ i, s i ∈ decodeAt B (interpretTags d (code n p)) [] hc := by
      change (¬ rawValid (interpretTags d (code n p)) ∨ _) ↔ _
      simp only [hc,not_true_eq_false,false_or]
      exact exists_congr fun s => and_congr_right fun _ =>
        forall_congr' fun _ => truthPositive_iff B hc _
    have hNeg : Signed d B false (code n p) x ↔
        x ∉ decodeAt B (interpretTags d (code n p)) [] hc := truthNegative_iff B hc x
    rw [he,hNeg]
    by_cases h : ∃ s : ℕ → X, (p,s) ∈ H ∧ ∀ i,
        s i ∈ decodeAt B (interpretTags d (code n p)) [] hc <;> simp [independentCell,hc,h]
  · simp [BadSource,independentCell,hc]

theorem independentCell_edgeFree (n : ℕ) (p : P) :
    ∀ s : ℕ → X, (p,s) ∈ H → ¬ ∀ i, s i ∈ independentCell d B code H n p := by
  intro s hs hr
  by_cases hc : rawValid (interpretTags d (code n p))
  · by_cases h : ∃ t : ℕ → X, (p,t) ∈ H ∧ ∀ i,
        t i ∈ decodeAt B (interpretTags d (code n p)) [] hc
    · simpa [independentCell,hc,h] using hr 0
    · exact h ⟨s,hs,fun i => by simpa [independentCell,hc,h] using hr i⟩
  · simpa [independentCell,hc] using hr 0

variable [MeasurableSpace X] (hB : ∀ a, MeasurableSet (B a))

include hB in
theorem independentCell_borel (n : ℕ) (p : P) :
    MeasurableSet (independentCell d B code H n p) := by
  by_cases hc : rawValid (interpretTags d (code n p))
  · by_cases h : ∃ s : ℕ → X, (p,s) ∈ H ∧ ∀ i,
        s i ∈ decodeAt B (interpretTags d (code n p)) [] hc
    · simp [independentCell,hc,h]
    · simpa only [independentCell,dite_eq_left hc,ite_eq_right h] using
        decodeAt_measurable B hB hc
  · simp [independentCell,hc]

include hB in
theorem empty_remainder_colors (p : P) (h : ∀ x, (p,x) ∉ Remaining d B code H) :
    BorelColorable {s : ℕ → X | (p,s) ∈ H} := by
  classical
  have hex (x : X) : ∃ n, x ∈ independentCell d B code H n p := by
    by_contra! hn
    exact h x ((remaining_iff d B code H p x).mpr hn)
  let c (x : X) := Nat.find (hex x)
  refine ⟨c,measurable_find hex fun n => independentCell_borel d B code H hB n p,?_⟩
  intro s hs
  rintro ⟨n,hn⟩
  exact independentCell_edgeFree d B code H n p s hs
    (fun i => (hn i) ▸ Nat.find_spec (hex (s i)))

variable [Countable A] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
  [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
  (hCode : ∀ n, Measurable (code n)) (hH : AnalyticSet H)

include hB hCode hH in
theorem badSource_analytic (n : ℕ) : AnalyticSet (BadSource d B code H n) := by
  let : PolishSpace (ℕ → X) := PolishSpace.mk
  let S := {p : P × (ℕ → X) | p ∈ H ∧ ∀ i, Signed d B true (code n p.1) (p.2 i)}
  have hAll : AnalyticSet {p : P × (ℕ → X) | ∀ i, Signed d B true (code n p.1) (p.2 i)} := by
    rw [show {p : P × (ℕ → X) | ∀ i, Signed d B true (code n p.1) (p.2 i)} =
        ⋂ i, {p | Signed d B true (code n p.1) (p.2 i)} by ext p; simp]
    apply AnalyticSet.iInter
    intro i
    change AnalyticSet ((fun w : P × (ℕ → X) => (code n w.1,w.2 i)) ⁻¹'
      {z : NatSyntax × X | Signed d B true z.1 z.2})
    exact analytic_measurable_preimage
      (((hCode n).comp measurable_fst).prodMk
        ((measurable_pi_apply i : Measurable (fun w : ℕ → X => w i)).comp measurable_snd))
      (truthSign_analytic d B hB true)
  have hS : AnalyticSet S := analytic_inter hH hAll
  have he : BadSource d B code H n =
      ((code n) ⁻¹' {c | ¬ rawValid (interpretTags d c)}) ∪ Prod.fst '' S := by
    ext p
    simp [BadSource,S]
  rw [he]
  exact analytic_union_exact (analytic_measurable_preimage (hCode n) (rawInvalid_analytic d))
    (hS.image_of_continuous continuous_fst)

include hB hCode hH in
theorem remaining_analytic : AnalyticSet (Remaining d B code H) := by
  have he : Remaining d B code H = ⋂ n,
      Prod.fst ⁻¹' BadSource d B code H n ∪
        {p : P × X | Signed d B false (code n p.1) p.2} := by
    ext z
    simp [Remaining]
  rw [he]
  exact AnalyticSet.iInter fun n => analytic_union_exact
    ((badSource_analytic d B code H hB hCode hH n).preimage continuous_fst)
    (analytic_measurable_preimage (((hCode n).comp measurable_fst).prodMk measurable_snd)
      (truthSign_analytic d B hB false))

end

#print axioms remaining_analytic
#print axioms empty_remainder_colors
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictParameterDigitStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory
open InvariantsUniversality.HKLColoring (analytic_inter)
open scoped Classical

theorem parameter_restricted_digit_quantification
    {A : Type u} [Countable A] {Z : Type v} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (tag : ℕ → A ⊕ Bool) (basic : A → Set (ℕ × ℕ))
    (hm : ∀ a, MeasurableSet (basic a))
    (code : ℕ → Z → NatSyntax) (hc : ∀ n, Measurable (code n))
    (reject : Set (Z × Baire)) (ha : AnalyticSet reject) :
    AnalyticSet {p : Z | ¬ ∃ n, code n p ∉ InvalidDigitReader tag basic ∧
      ∃ z, (code n p,z) ∈ ReadGraph tag basic ∧ (p,z) ∉ reject} := by
  let EmptyIndex (n : ℕ) : Set Z :=
    (code n ⁻¹' InvalidDigitReader tag basic) ∪
      Prod.fst '' ({p : Z × Baire | (code n p.1,p.2) ∈ ReadGraph tag basic} ∩ reject)
  have hCode (n : ℕ) : AnalyticSet (EmptyIndex n) := by
    apply analytic_union_exact
    · exact analytic_measurable_preimage (hc n) (invalidDigitReader_analytic tag basic hm)
    · apply AnalyticSet.image_of_continuous _ continuous_fst
      apply analytic_inter _ ha
      exact analytic_measurable_preimage (((hc n).comp measurable_fst).prodMk measurable_snd)
        (ReadGraph_analytic _ _ hm)
  convert AnalyticSet.iInter hCode using 1
  ext p
  simp only [mem_ofPred_eq,mem_iInter,not_exists,EmptyIndex,mem_union,mem_preimage]
  apply forall_congr'
  intro n
  by_cases hb : code n p ∈ InvalidDigitReader tag basic
  · simp [hb]
  · obtain ⟨z,hz,hu⟩ := validDigitReader_unique tag basic (code n p) hb
    simp only [hb,not_false_eq_true,true_and,false_or]
    constructor
    · intro h
      exact ⟨(p,z),⟨hz,by_contra (fun hn => h ⟨z,hz,hn⟩)⟩,rfl⟩
    · rintro ⟨⟨p',w⟩,⟨hw,hRw⟩,rfl⟩ ⟨v,hv,hNv⟩
      have heq : v=w := (hu _ hv).trans (hu _ hw).symm
      exact hNv (heq.symm ▸ hRw)

theorem universal_over_parameter_restricted_digit_quantification
    {A : Type u} [Countable A] {P : Type v} {X : Type w}
    [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (tag : ℕ → A ⊕ Bool) (basic : A → Set (ℕ × ℕ))
    (hm : ∀ a, MeasurableSet (basic a))
    (code : ℕ → (P × X) → NatSyntax) (hc : ∀ n, Measurable (code n))
    (reject : Set ((P × X) × Baire)) (ha : AnalyticSet reject) :
    AnalyticSet {p : P | ¬ ∀ x : X, ∃ n, code n (p,x) ∉ InvalidDigitReader tag basic ∧
      ∃ z, (code n (p,x),z) ∈ ReadGraph tag basic ∧ ((p,x),z) ∉ reject} := by
  have h := parameter_restricted_digit_quantification tag basic hm code hc reject ha
  convert h.image_of_continuous continuous_fst using 1
  ext p
  simp

#print axioms parameter_restricted_digit_quantification
#print axioms universal_over_parameter_restricted_digit_quantification
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictCompactColumnStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory TopologicalSpace
open InvariantsUniversality.HKLColoring (analytic_inter)
open scoped Classical

def readTree (z : Baire) : TreeCode :=
  fun p => decide (z (Encodable.encode p) ≠ 0)

theorem readTree_continuous : Continuous readTree := by
  apply continuous_pi
  intro p
  exact (continuous_of_discreteTopology : Continuous (fun n : ℕ => decide (n ≠ 0))).comp
    (continuous_apply (Encodable.encode p))

section
variable {Z : Type v} (negative : Set (Z × Baire))

def CompactReject : Set (Z × Baire) :=
  {x | ¬ GoodCompactTree (readTree x.2) ∨
    ∃ y, y ∈ branches (readTree x.2) ∧ (x.1,y) ∈ negative}

theorem compactReject_analytic [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (hn : AnalyticSet negative) :
    AnalyticSet (CompactReject negative) := by
  let R : Set ((Z × Baire) × Baire) :=
    {p | p.2 ∈ branches (readTree p.1.2) ∧ (p.1.1,p.2) ∈ negative}
  rw [show CompactReject negative =
    ((fun x : Z × Baire => readTree x.2) ⁻¹' {A | GoodCompactTree A}ᶜ) ∪ Prod.fst '' R by
      ext x; simp [CompactReject,R]]
  refine analytic_union_exact
    ((readTree_continuous.comp continuous_snd).measurable goodCompactTree_borel.compl).analyticSet ?_
  have hC : Continuous (fun p : (Z × Baire) × Baire => (readTree p.1.2,p.2)) :=
    (readTree_continuous.comp continuous_fst.snd).prodMk continuous_snd
  have hN : Continuous (fun p : (Z × Baire) × Baire => (p.1.1,p.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  exact (analytic_inter ((branch_joint_closed.preimage hC).analyticSet) (hn.preimage hN)).image_of_continuous
    continuous_fst

end

section
variable {A : Type u} {P : Type v} {X : Type w}
    (tag : ℕ → A ⊕ Bool) (basic : A → Set (ℕ × ℕ))
    (reader : (P × X) → NatSyntax) (negative : Set ((P × X) × Baire))

def ValidCompactColumn : Set P :=
  {p | ∀ x : X, reader (p,x) ∉ InvalidDigitReader tag basic ∧
    ∃ z, (reader (p,x),z) ∈ ReadGraph tag basic ∧ ((p,x),z) ∉ CompactReject negative}

def CompactColumnGraph : Set (P × X × TreeCode) :=
  {p | ∃ z, (reader (p.1,p.2.1),z) ∈ ReadGraph tag basic ∧ readTree z=p.2.2}

theorem validCompactColumn_exact (p : P) :
    p ∈ ValidCompactColumn tag basic reader negative ↔
      ∀ x : X, (reader (p,x) ∉ InvalidDigitReader tag basic) ∧
        (∃! T : TreeCode, (p,x,T) ∈ CompactColumnGraph tag basic reader) ∧
        ∀ T, (p,x,T) ∈ CompactColumnGraph tag basic reader →
          GoodCompactTree T ∧ ∀ y ∈ branches T, ((p,x),y) ∉ negative := by
  constructor
  · intro hp x
    obtain ⟨hv,z,hz,hn⟩ := hp x
    obtain ⟨w,hw,hu⟩ := validDigitReader_unique tag basic (reader (p,x)) hv
    have hTree : ∀ T, (p,x,T) ∈ CompactColumnGraph tag basic reader → T=readTree z := by
      rintro T ⟨y,hy,rfl⟩
      exact congrArg readTree ((hu y hy).trans (hu z hz).symm)
    refine ⟨hv,⟨readTree z,⟨z,hz,rfl⟩,hTree⟩,?_⟩
    intro T hT
    rw [hTree _ hT]
    refine ⟨by by_contra hy; exact hn (Or.inl hy),fun y hy hh => hn (Or.inr ⟨y,hy,hh⟩)⟩
  · intro hp x
    obtain ⟨hV,⟨T,hT,_⟩,hGood⟩ := hp x
    obtain ⟨z,hz,rfl⟩ := hT
    have hh := hGood (readTree z) ⟨z,hz,rfl⟩
    exact ⟨hV,z,hz,fun h => match h with
      | Or.inl h0 => h0 hh.1
      | Or.inr ⟨y,hy,hn⟩ => hh.2 y hy hn⟩

variable [Countable A]
  [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Analytic invalidity for a whole compact column from one raw digit reader
per x. Totality is checked by countable signed digit tests, with no
unrestricted projection of a coanalytic graph. -/
theorem invalidCompactColumn_analytic (hm : ∀ a, MeasurableSet (basic a))
    (hr : Measurable reader) (hn : AnalyticSet negative) :
    AnalyticSet ((ValidCompactColumn tag basic reader negative)ᶜ) := by
  have h := universal_over_parameter_restricted_digit_quantification tag basic hm
    (fun _ => reader) (fun _ => hr) (CompactReject negative) (compactReject_analytic negative hn)
  convert h using 1
  ext p
  simp [ValidCompactColumn]

theorem compactColumnGraph_analytic (hm : ∀ a, MeasurableSet (basic a))
    (hr : Measurable reader) :
    AnalyticSet (CompactColumnGraph tag basic reader) := by
  let G : Set ((P×X) × Baire) := {p | (reader p.1,p.2) ∈ ReadGraph tag basic}
  let F (p : (P×X) × Baire) := (p.1.1,p.1.2,readTree p.2)
  have he : CompactColumnGraph tag basic reader = F '' G := by
    ext ⟨p,x,T⟩
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨((p,x),z),hz,rfl⟩
    · rintro ⟨⟨⟨p',x'⟩,z⟩,hz,hEq⟩
      rw [← hEq]
      exact ⟨z,hz,rfl⟩
  rw [he]
  exact (analytic_measurable_preimage ((hr.comp measurable_fst).prodMk measurable_snd)
    (ReadGraph_analytic tag basic hm)).image_of_continuous
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk (readTree_continuous.comp continuous_snd)))

end

#print axioms validCompactColumn_exact
#print axioms invalidCompactColumn_analytic
#print axioms compactColumnGraph_analytic
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictLocalCompactReadStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory TopologicalSpace
open scoped Classical

variable {A : Type u} {P : Type v}
  (tag : ℕ→A ⊕ Bool) (basic : A→Set (ℕ×ℕ))
  (reader : P→NatSyntax) (negative : Set (P×Baire))

def LocallyValidCompactRead : Set P :=
  {p | reader p ∉ InvalidDigitReader tag basic ∧
    ∃ z, (reader p,z) ∈ ReadGraph tag basic ∧ (p,z) ∉ CompactReject negative}

def LocalCompactContains : Set (P×Baire) :=
  {x | reader x.1 ∉ InvalidDigitReader tag basic ∧
    ∃ z, (reader x.1,z) ∈ ReadGraph tag basic ∧ (x.1,z) ∉ CompactReject negative ∧
      x.2∈branches (readTree z)}

variable [Countable A] [TopologicalSpace P] [PolishSpace P]
  [MeasurableSpace P] [BorelSpace P]
  (hm : ∀ a, MeasurableSet (basic a)) (hr : Measurable reader) (hn : AnalyticSet negative)

include hm hr hn in
theorem locallyInvalidCompactRead_analytic :
    AnalyticSet (LocallyValidCompactRead tag basic reader negative)ᶜ := by
  have h := parameter_restricted_digit_quantification tag basic hm (fun _ => reader)
    (fun _ => hr) (CompactReject negative) (compactReject_analytic negative hn)
  convert h using 1
  ext p
  simp [LocallyValidCompactRead]

include hm hr hn in
theorem localCompactNotContains_analytic :
    AnalyticSet (LocalCompactContains tag basic reader negative)ᶜ := by
  let F (x : (P×Baire)×Baire) := (x.1.1,x.2)
  let G (x : (P×Baire)×Baire) := (readTree x.2,x.1.2)
  have hF : Continuous F := continuous_fst.fst.prodMk continuous_snd
  have hG : Continuous G := (readTree_continuous.comp continuous_snd).prodMk continuous_fst.snd
  let W := F ⁻¹' CompactReject negative ∪
    G ⁻¹' {y : TreeCode×Baire | y.2∈branches y.1}ᶜ
  have hW : AnalyticSet W :=
    analytic_union_exact ((compactReject_analytic negative hn).preimage hF)
      ((branch_joint_closed.preimage hG).isOpen_compl.measurableSet.analyticSet)
  have cert := parameter_restricted_digit_quantification tag basic hm
    (fun _ => reader ∘ Prod.fst) (fun _ => hr.comp measurable_fst) W hW
  convert cert using 1
  ext x
  simp [LocalCompactContains,W,F,G]

variable (bank : ℕ→P→NatSyntax)

include hm hn in
/-- Countable residual exclusion over actual compact readers: the
complement of their complete local coverage is uniformly analytic,
without treating an arbitrary Borel list as same-parameter. -/
theorem outside_localCompact_bank_analytic (hbank : ∀ i, Measurable (bank i))
    (positive : Set (P×Baire)) (hpos : AnalyticSet positive) :
    AnalyticSet {x ∈ positive | ∀ i, x∉LocalCompactContains tag basic (bank i) negative} := by
  convert InvariantsUniversality.HKLColoring.analytic_inter hpos
    (AnalyticSet.iInter (fun i => localCompactNotContains_analytic tag basic (bank i) negative hm (hbank i) hn)) using 1
  ext x
  simp

#print axioms locallyInvalidCompactRead_analytic
#print axioms outside_localCompact_bank_analytic
end InvariantsUniversality.CompactIncompatibility.TreeLower

-- exact source: IUCompactConflictTreeRankCoreStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.TreeRankReader
open Set Function
open scoped Classical

def Child (T : TreeCode) (q p : List ℕ) : Prop :=
  ∃ i, q=p++[i] ∧ T p=true ∧ T q=true

def under (u w : List ℕ) : List ℕ := u ++ w.reverse

@[simp] theorem under_nil (u : List ℕ) : under u [] = u := by simp [under]

@[simp] theorem under_cons (u w : List ℕ) (i : ℕ) :
    under u (i::w) = under u w ++ [i] := by simp [under,List.append_assoc]

def ValidPath (T : TreeCode) (u : List ℕ) : List ℕ → Prop
  | [] => True
  | i::w => ValidPath T u w ∧ Child T (under u (i::w)) (under u w)

theorem pathAcc {T : TreeCode} {u : List ℕ} (hu : Acc (Child T) u)
    {w : List ℕ} (hw : ValidPath T u w) : Acc (Child T) (under u w) := by
  induction w with
  | nil => simpa only [under_nil] using hu
  | cons i w ih => exact (ih hw.1).inv hw.2

def Simulation (T S : TreeCode) (u v : List ℕ) (F : List ℕ → List ℕ) : Prop :=
  F [] = v ∧ ∀ w i, ValidPath T u (i::w) → Child S (F (i::w)) (F w)

def Simulates (T S : TreeCode) (u v : List ℕ) : Prop := ∃ F, Simulation T S u v F

theorem acc_of_simulation_aux {T S : TreeCode} {u v : List ℕ} {F : List ℕ → List ℕ}
    (hF : Simulation T S u v F) {t : List ℕ} (ht : Acc (Child S) t) :
    ∀ w, ValidPath T u w → F w=t → Acc (Child T) (under u w) := by
  induction ht with
  | intro t ht ih =>
    intro w hw he
    constructor
    rintro q ⟨i,hqi,hp,hq⟩
    have hp' : ValidPath T u (i::w) := ⟨hw,⟨i,under_cons _ _ _,hp,by rwa [under_cons,← hqi]⟩⟩
    have hStep := hF.2 w i hp'
    rw [he] at hStep
    rw [hqi,← under_cons]
    exact ih _ hStep _ hp' rfl

theorem acc_of_simulation {T S : TreeCode} {u v : List ℕ} {F : List ℕ → List ℕ}
    (hF : Simulation T S u v F) (hv : Acc (Child S) v) : Acc (Child T) u := by
  simpa only [under_nil] using acc_of_simulation_aux hF hv [] trivial hF.1

theorem rank_le_of_simulation_aux {T S : TreeCode} {u v : List ℕ} {F : List ℕ → List ℕ}
    (hF : Simulation T S u v F) {t : List ℕ} (ht : Acc (Child S) t) :
    ∀ w, ValidPath T u w → F w=t → ∀ hW : Acc (Child T) (under u w), hW.rank ≤ ht.rank := by
  induction ht with
  | intro t ht ih =>
    intro w hw he hW
    rw [Acc.rank_eq hW]
    apply Ordinal.iSup_le
    rintro ⟨q,hq⟩
    have hqCopy := hq
    obtain ⟨i,hi,hp,hq'⟩ := hqCopy
    have hp' : ValidPath T u (i::w) := ⟨hw,⟨i,under_cons _ _ _,hp,by rwa [under_cons,← hi]⟩⟩
    have hStep := hF.2 w i hp'
    rw [he] at hStep
    refine Order.succ_le_of_lt ((?_ : (hW.inv hq).rank ≤ (ht _ hStep).rank).trans_lt
      (Acc.rank_lt_of_rel (Acc.intro t ht) hStep))
    have e : under u (i::w) = q := (under_cons _ _ _).trans hi.symm
    have hChild : Acc (Child T) (under u (i::w)) := e.symm ▸ hW.inv hq
    have hr := ih (F (i::w)) hStep (i::w) hp' rfl hChild
    cases e
    exact hr

theorem rank_le_of_simulation {T S : TreeCode} {u v : List ℕ} {F : List ℕ → List ℕ}
    (hF : Simulation T S u v F) (hu : Acc (Child T) u) (hv : Acc (Child S) v) :
    hu.rank ≤ hv.rank := by
  simpa only [under_nil] using rank_le_of_simulation_aux hF hv [] trivial hF.1 (by
    simpa only [under_nil] using hu)

theorem target_child_with_rank {S : TreeCode} {v : List ℕ} (hv : Acc (Child S) v)
    {α : Ordinal.{0}} (h : α<hv.rank) :
    ∃ w, ∃ hw : Child S w v, α ≤ (hv.inv hw).rank := by
  rw [Acc.rank_eq,Ordinal.lt_iSup_iff] at h
  obtain ⟨⟨w,hw⟩,h⟩ := h
  exact ⟨w,hw,Order.lt_succ_iff.mp h⟩

structure Lift {T S : TreeCode} {u : List ℕ} (hu : Acc (Child T) u)
    (w : List ℕ) (hw : ValidPath T u w) where
  node : List ℕ
  acc : Acc (Child S) node
  rankBound : (pathAcc hu hw).rank ≤ acc.rank

theorem findLiftChild {T S : TreeCode} {u : List ℕ} {hu : Acc (Child T) u}
    {w : List ℕ} {i : ℕ} (hw : ValidPath T u (i::w))
    (F : Lift (S:=S) hu w hw.1) :
    ∃ z : Lift (S:=S) hu (i::w) hw, Child S z.node F.node := by
  have hlt : (pathAcc hu hw).rank < (pathAcc hu hw.1).rank :=
    Acc.rank_lt_of_rel (pathAcc hu hw.1) hw.2
  obtain ⟨v,hv,hBound⟩ := target_child_with_rank F.acc (hlt.trans_le F.rankBound)
  exact ⟨⟨v,F.acc.inv hv,hBound⟩,hv⟩

theorem pathRank_congr {T : TreeCode} {u v : List ℕ} (h : u=v)
    (hu : Acc (Child T) u) (hv : Acc (Child T) v) : hu.rank=hv.rank := by
  subst v
  rfl

noncomputable def liftPath {T S : TreeCode} {u v : List ℕ}
    (hu : Acc (Child T) u) (hv : Acc (Child S) v) (hr : hu.rank ≤ hv.rank) :
    ∀ w : List ℕ, (hw : ValidPath T u w) → Lift (S:=S) hu w hw
  | [],hw => ⟨v,hv,(pathRank_congr (under_nil u) (pathAcc hu hw) hu).trans_le hr⟩
  | _i::w,hw => Classical.choose (findLiftChild hw (liftPath hu hv hr w hw.1))

theorem simulation_of_rank_le {T S : TreeCode} {u v : List ℕ}
    (hu : Acc (Child T) u) (hv : Acc (Child S) v) (hr : hu.rank ≤ hv.rank) :
    Simulates T S u v := by
  classical
  let F (w : List ℕ) := if hw : ValidPath T u w then (liftPath hu hv hr w hw).node else []
  refine ⟨F,?_,?_⟩
  · change (if hw : ValidPath T u [] then (liftPath hu hv hr [] hw).node else []) = v
    rw [dite_eq_left (show ValidPath T u [] from trivial)]
    rfl
  · intro w i hi
    unfold F
    rw [dite_eq_left hi,dite_eq_left hi.1]
    exact Classical.choose_spec (findLiftChild hi (liftPath hu hv hr w hi.1))

/-- Literal full-tree simulation comparison. With an accessible right
root it certifies precisely accessibility of the left root and the
nonstrict rank inequality. Off-domain ill-founded flags cannot be
confused with accessible nodes. -/
theorem simulates_iff_rank_le {T S : TreeCode} {u v : List ℕ} (hv : Acc (Child S) v) :
    Simulates T S u v ↔ ∃ hu : Acc (Child T) u, hu.rank ≤ hv.rank := by
  constructor
  · rintro ⟨F,hF⟩
    exact ⟨acc_of_simulation hF hv,rank_le_of_simulation hF _ hv⟩
  · rintro ⟨hu,hr⟩
    exact simulation_of_rank_le hu hv hr

theorem strict_simulates_iff_rank_lt {T S : TreeCode} {u v : List ℕ} (hv : Acc (Child S) v) :
    (∃ a, Child S a v ∧ Simulates T S u a) ↔ ∃ hu : Acc (Child T) u, hu.rank < hv.rank := by
  constructor
  · rintro ⟨a,ha,hSim⟩
    obtain ⟨hu,h⟩ := (simulates_iff_rank_le (hv.inv ha)).mp hSim
    exact ⟨hu,h.trans_lt (Acc.rank_lt_of_rel hv ha)⟩
  · rintro ⟨hu,h⟩
    obtain ⟨a,ha,hr⟩ := target_child_with_rank hv h
    exact ⟨a,ha,simulation_of_rank_le hu (hv.inv ha) hr⟩

#print axioms simulates_iff_rank_le
#print axioms strict_simulates_iff_rank_lt
end InvariantsUniversality.CompactIncompatibility.TreeLower.TreeRankReader


-- exact source: IUCompactConflictRankAnalyticStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.TreeRankReader
open Set Function MeasureTheory
open scoped Classical

instance treeCodePolish : PolishSpace TreeCode := by constructor

theorem acc_child_root_iff (T : TreeCode) : Acc (Child T) [] ↔ NoBranch T := by
  constructor
  · intro ha
    rintro ⟨x,hx⟩
    apply (not_acc_iff_exists_descending_chain.mpr ⟨prefixOf x,rfl,?_⟩) ha
    exact fun n => ⟨x n,PairedSeparator.prefixOf_succ x n,hx n,hx (n+1)⟩
  · intro h
    by_contra hn
    obtain ⟨w,hw,hwC⟩ := not_acc_iff_exists_descending_chain.mp hn
    choose x he using hwC
    have hPrefix (n : ℕ) : w n = prefixOf x n := by
      induction n with
      | zero => exact hw
      | succ n ih => rw [(he n).1,ih,PairedSeparator.prefixOf_succ]
    apply h
    exact ⟨x,fun n => hPrefix n ▸ (he n).2.1⟩

theorem childMeasurable (u v : List ℕ) :
    MeasurableSet {T : TreeCode | Child T u v} := by
  have h (w : List ℕ) : MeasurableSet {T : TreeCode | T w=true} := by
    change MeasurableSet ((fun T : TreeCode => T w) ⁻¹' ({true}:Set Bool))
    exact (measurable_pi_apply w) (measurableSet_singleton true)
  rw [show {T : TreeCode | Child T u v} =
    ⋃ i : ℕ, {T : TreeCode | u=v++[i]} ∩ ({T : TreeCode | T v=true} ∩ {T : TreeCode | T u=true})
    by ext T; simp [Child]]
  exact MeasurableSet.iUnion fun _ => (MeasurableSet.const _).inter ((h _).inter (h _))

theorem validPathMeasurable (u w : List ℕ) :
    MeasurableSet {T : TreeCode | ValidPath T u w} := by
  induction w with
  | nil => exact MeasurableSet.univ
  | cons i w ih => exact ih.inter (childMeasurable (under u (i::w)) (under u w))

def mapOfWitness (r : Baire) (w : List ℕ) : List ℕ := wordAt (r (Encodable.encode w))

theorem mapOfWitness_surjective : Surjective mapOfWitness := by
  intro F
  let r : Baire := fun n => Encodable.encode (F (wordAt n))
  refine ⟨r,?_⟩
  funext w
  simp [mapOfWitness,r,wordAt]

/-- Simulation witnesses are a countable bank of local tree-label and word
tests. No rank appears in this analytic presentation. -/
theorem simulation_analytic (u v : List ℕ) :
    AnalyticSet {p : TreeCode×TreeCode | Simulates p.1 p.2 u v} := by
  let Q := (TreeCode×TreeCode)×Baire
  let W : Set Q := {p | Simulation p.1.1 p.1.2 u v (mapOfWitness p.2)}
  have hEncode (w l : List ℕ) : MeasurableSet {p : Q | mapOfWitness p.2 w=l} := by
    change MeasurableSet ((fun p : Q => p.2 (Encodable.encode w)) ⁻¹'
      {n : ℕ | wordAt n=l})
    exact ((measurable_pi_apply _).comp measurable_snd) (Set.Countable.measurableSet (Set.to_countable _))
  have hPath (w : List ℕ) : MeasurableSet {p : Q | ValidPath p.1.1 u w} :=
    measurable_fst.fst (validPathMeasurable u w)
  have hChild (w : List ℕ) (i : ℕ) : MeasurableSet {p : Q |
      Child p.1.2 (mapOfWitness p.2 (i::w)) (mapOfWitness p.2 w)} := by
    rw [show {p : Q | Child p.1.2 (mapOfWitness p.2 (i::w)) (mapOfWitness p.2 w)} =
      ⋃ a : List ℕ, ⋃ b : List ℕ,
        {p : Q | mapOfWitness p.2 (i::w)=a} ∩ {p : Q | mapOfWitness p.2 w=b} ∩
          {p : Q | Child p.1.2 a b} by
        ext z
        simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
        constructor
        · exact fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩
        · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩
          exact h]
    exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
      ((hEncode _ a).inter (hEncode _ b)).inter (measurable_fst.snd (childMeasurable a b))
  have hW : MeasurableSet W := by
    rw [show W = {p : Q | mapOfWitness p.2 []=v} ∩ ⋂ w : List ℕ, ⋂ i : ℕ,
      {p : Q | ValidPath p.1.1 u (i::w) → Child p.1.2 (mapOfWitness p.2 (i::w)) (mapOfWitness p.2 w)} by
      ext p; simp [W,Simulation]]
    exact (hEncode [] v).inter (MeasurableSet.iInter fun w => MeasurableSet.iInter fun i =>
      measurable_implication (hPath (i::w)) (hChild w i))
  have hEq : {p : TreeCode×TreeCode | Simulates p.1 p.2 u v} = Prod.fst '' W := by
    ext p
    constructor
    · rintro ⟨F,hF⟩
      obtain ⟨r,rfl⟩ := mapOfWitness_surjective F
      exact ⟨(p,r),hF,rfl⟩
    · rintro ⟨⟨p,r⟩,hr,rfl⟩
      exact ⟨mapOfWitness r,hr⟩
  rw [hEq]
  exact hW.analyticSet.image_of_continuous continuous_fst

theorem strict_simulation_analytic (u v : List ℕ) :
    AnalyticSet {p : TreeCode×TreeCode | ∃ a, Child p.2 a v ∧ Simulates p.1 p.2 u a} := by
  rw [show {p : TreeCode×TreeCode | ∃ a, Child p.2 a v ∧ Simulates p.1 p.2 u a} =
    ⋃ a : List ℕ, {p | Child p.2 a v} ∩ {p | Simulates p.1 p.2 u a} by ext p; simp]
  exact AnalyticSet.iUnion fun a =>
    InvariantsUniversality.HKLColoring.analytic_inter
      (measurable_snd (childMeasurable a v)).analyticSet (simulation_analytic u a)

#print axioms acc_child_root_iff
#print axioms simulation_analytic
#print axioms strict_simulation_analytic
end InvariantsUniversality.CompactIncompatibility.TreeLower.TreeRankReader


-- exact source: IUCompactConflictRankSelectStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.TreeRankReader
open Set Function MeasureTheory
open InvariantsUniversality.HKLColoring (analytic_inter)
open scoped Classical

def RankChosen (T : ℕ → TreeCode) (n : ℕ) : Prop :=
  Acc (Child (T n)) [] ∧
  (∀ m, m<n → ¬ Simulates (T m) (T n) [] []) ∧
  ∀ m, n<m → ¬ ∃ a, Child (T n) a [] ∧ Simulates (T m) (T n) [] a

theorem rankChosen_of_accessible (T : ℕ → TreeCode)
    (h : ∃ n, Acc (Child (T n)) []) : ∃! n, RankChosen T n := by
  classical
  let R : Set Ordinal.{0} := {a | ∃ n, ∃ h : Acc (Child (T n)) [], h.rank=a}
  have hR : R.Nonempty := by
    obtain ⟨n,hn⟩ := h
    exact ⟨hn.rank,n,hn,rfl⟩
  let o := WellFoundedLT.min R hR
  have ho : o ∈ R := wellFounded_lt.min_mem _ _
  have hMin (m : ℕ) (hm : Acc (Child (T m)) []) : o≤hm.rank :=
    le_of_not_gt (wellFounded_lt.not_lt_min R (show hm.rank∈R from ⟨m,hm,rfl⟩))
  have hE : ∃ n, ∃ hn : Acc (Child (T n)) [], hn.rank=o := ho
  let n := Nat.find hE
  obtain ⟨hn,hnEq⟩ := Nat.find_spec hE
  have pick : RankChosen T n := by
    refine ⟨hn,?_ ,?_⟩
    · intro m hm hs
      obtain ⟨ha,hA⟩ := (simulates_iff_rank_le hn).mp hs
      have hEq : ha.rank=o := le_antisymm (hnEq ▸ hA) (hMin m ha)
      exact Nat.find_min hE hm ⟨ha,hEq⟩
    · intro m _ hs
      obtain ⟨ha,hA⟩ := (strict_simulates_iff_rank_lt hn).mp hs
      exact ((hnEq ▸ hA : ha.rank<o).not_ge) (hMin m ha)
  refine ⟨n,pick,fun m hm => ?_⟩
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · by_cases hr : hm.1.rank≤hn.rank
    · exact False.elim (pick.2.1 m hmn (simulation_of_rank_le hm.1 hn hr))
    · exact False.elim (hm.2.2 n hmn ((strict_simulates_iff_rank_lt hm.1).mpr ⟨hn,lt_of_not_ge hr⟩))
  · exact hmn
  · by_cases hr : hn.rank≤hm.1.rank
    · exact False.elim (hm.2.1 n hmn (simulation_of_rank_le hn hm.1 hr))
    · exact False.elim (pick.2.2 m hmn ((strict_simulates_iff_rank_lt hn).mpr ⟨hm.1,lt_of_not_ge hr⟩))

theorem rootHasBranch_analytic : AnalyticSet {T : TreeCode | ¬ Acc (Child T) []} := by
  let W : Set (TreeCode×Baire) := {p | OnBranch p.1 p.2}
  have hW : MeasurableSet W := by
    rw [show W = ⋂ n : ℕ, {p : TreeCode×Baire | p.1 (prefixOf p.2 n)=true} by
      ext p; simp [W,OnBranch]]
    apply MeasurableSet.iInter
    intro n
    have hP (w : List ℕ) : MeasurableSet {x : Baire | prefixOf x n=w} :=
      (prefixOf_borel_clopen n {w}).isClosed.measurableSet
    rw [show {p : TreeCode×Baire | p.1 (prefixOf p.2 n)=true} =
      ⋃ w : List ℕ, {p : TreeCode×Baire | prefixOf p.2 n=w} ∩ {p : TreeCode×Baire | p.1 w=true} by
      ext p
      simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
      constructor
      · exact fun h => ⟨_,rfl,h⟩
      · rintro ⟨_,rfl,h⟩
        exact h]
    apply MeasurableSet.iUnion
    intro w
    have hw : MeasurableSet {p : TreeCode×Baire | p.1 w=true} := by
      change MeasurableSet ((fun p : TreeCode×Baire => p.1 w) ⁻¹' ({true}:Set Bool))
      exact ((measurable_pi_apply w).comp measurable_fst) (measurableSet_singleton true)
    exact (measurable_snd (hP w)).inter hw
  have hEq : {T : TreeCode | ¬ Acc (Child T) []} = Prod.fst '' W := by
    ext T
    rw [show T ∈ {T : TreeCode | ¬ Acc (Child T) []} ↔ ¬ NoBranch T from not_congr (acc_child_root_iff T)]
    simp [NoBranch,W]
  rw [hEq]
  exact hW.analyticSet.image_of_continuous continuous_fst

section
variable {P : Type u} [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    (T : ℕ → P → TreeCode) (hm : ∀ n, Measurable (T n))

include hm in
theorem notRankChosen_analytic (n : ℕ) :
    AnalyticSet {p | ¬ RankChosen (fun j => T j p) n} := by
  have h1 : AnalyticSet {p | ¬ Acc (Child (T n p)) []} :=
    analytic_measurable_preimage (hm n) rootHasBranch_analytic
  have h2 (m : ℕ) : AnalyticSet {p | Simulates (T m p) (T n p) [] []} :=
    analytic_measurable_preimage ((hm m).prodMk (hm n)) (simulation_analytic [] [])
  have h3 (m : ℕ) : AnalyticSet {p | ∃ a, Child (T n p) a [] ∧ Simulates (T m p) (T n p) [] a} :=
    analytic_measurable_preimage ((hm m).prodMk (hm n)) (strict_simulation_analytic [] [])
  have h2' (m : ℕ) : AnalyticSet {p | m<n ∧ Simulates (T m p) (T n p) [] []} := by
    by_cases h : m<n
    · simpa only [h,true_and] using h2 m
    · simpa only [h,false_and,Set.ofPred_false] using (analyticSet_empty (α := P))
  have h3' (m : ℕ) : AnalyticSet {p | n<m ∧ ∃ a,
      Child (T n p) a [] ∧ Simulates (T m p) (T n p) [] a} := by
    by_cases h : n<m
    · simpa only [h,true_and] using h3 m
    · simpa only [h,false_and,Set.ofPred_false] using (analyticSet_empty (α := P))
  convert analytic_union_exact h1
    (analytic_union_exact (AnalyticSet.iUnion h2') (AnalyticSet.iUnion h3')) using 1
  ext p
  simp [RankChosen,not_forall]
  have hE : (¬ ∀ m < n, ¬ Simulates (T m p) (T n p) [] []) ↔
      ∃ m < n, Simulates (T m p) (T n p) [] [] := by push Not; rfl
  rw [imp_iff_not_or,imp_iff_not_or,hE]

include hm in
/-- Countable coanalytic selection at the literal tree-presentation
interface. If some row is well-founded, there is one least-rank choice
with first-index tie breaking; if every row is ill-founded, no row
is selected. Every rejected-index set has an analytic presentation. -/
theorem countable_rank_choice_measurable (hT : ∀ p : P, ∃ n, Acc (Child (T n p)) []) :
    ∃ f : P → ℕ, Measurable f ∧ ∀ p, RankChosen (fun n => T n p) (f p) := by
  classical
  let f (p : P) := Classical.choose ((rankChosen_of_accessible _ (hT p)).exists)
  have hf (p : P) : RankChosen (fun n => T n p) (f p) :=
    Classical.choose_spec ((rankChosen_of_accessible _ (hT p)).exists)
  have hUnique (p : P) (n : ℕ) (hn : RankChosen (fun n => T n p) n) : f p=n := by
    obtain ⟨m,hM,hu⟩ := rankChosen_of_accessible _ (hT p)
    exact (hu _ (hf p)).trans (hu _ hn).symm
  refine ⟨f,measurable_to_countable' fun n => ?_,hf⟩
  let Q : Set P := {p | RankChosen (fun n => T n p) n}
  have hn : {p | f p=n} = Q := by
    ext p
    change f p=n ↔ RankChosen (fun n => T n p) n
    exact ⟨fun h => h ▸ hf p, hUnique p n⟩
  change MeasurableSet {p | f p=n}
  rw [hn]
  have hN : AnalyticSet Qᶜ := notRankChosen_analytic T hm n
  have hQ : AnalyticSet Q := by
    rw [show Q = ⋂ m : {m : ℕ // m≠n}, {p | ¬ RankChosen (fun j => T j p) m.val} by
      ext p
      simp only [Q,mem_ofPred_eq,mem_iInter]
      constructor
      · intro h m hM
        exact m.2 ((hUnique p m.val hM).symm.trans (hUnique p n h))
      · intro h
        by_contra hn
        by_cases he : f p=n
        · exact hn (he ▸ hf p)
        · exact h ⟨f p,he⟩ (hf p)]
    let : Nonempty {m : ℕ // m≠n} := ⟨⟨n+1,by omega⟩⟩
    exact AnalyticSet.iInter fun m => notRankChosen_analytic T hm m
  exact hQ.measurableSet_of_compl hN

end

#print axioms rankChosen_of_accessible
#print axioms notRankChosen_analytic
#print axioms countable_rank_choice_measurable
end InvariantsUniversality.CompactIncompatibility.TreeLower.TreeRankReader


-- exact source: IUCompactConflictCoanalyticNumberChoiceStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.TreeRankReader
open Set Function MeasureTheory
open scoped Classical

/-- Kreisel's countable-choice shape, without an arbitrary choice of a
code on individual inputs. Both signs are presented uniformly analytic
even off the domain. Exactness is only asserted where some candidate
passes. -/
theorem coanalytic_number_choice_signed (R : ℕ→Set Baire)
    (hR : ∀ n, AnalyticSet (R n)ᶜ) :
    ∃ Y N : ℕ→Set Baire, (∀ n, AnalyticSet (Y n)) ∧ (∀ n, AnalyticSet (N n)) ∧
      ∀ p : Baire, (∃ n, p ∈ R n) →
        ∃ n, p∈R n ∧ ∀ m, (p∈Y m ↔ m=n) ∧ (p∈N m ↔ m≠n) := by
  choose T hT hEq using fun n => noBranch_continuous_reduction (hR n)
  let A (n : ℕ) (p : Baire) : TreeCode := (T n p).val
  have hA (n : ℕ) : Measurable (A n) := (continuous_subtype_val.comp (hT n)).measurable
  let N (n : ℕ) : Set Baire := {p | ¬ RankChosen (fun i => A i p) n}
  let Y (n : ℕ) : Set Baire := ⋂ k : {k : ℕ // k≠n}, N k.val
  have hn (n : ℕ) : AnalyticSet (N n) := notRankChosen_analytic A hA n
  have hy (n : ℕ) : AnalyticSet (Y n) := by
    let : Nonempty {k : ℕ // k≠n} := ⟨⟨n+1,Nat.succ_ne_self n⟩⟩
    exact AnalyticSet.iInter (fun k => hn k.val)
  refine ⟨Y,N,hy,hn,fun p hp => ?_⟩
  have hL (n : ℕ) : p∈R n ↔ Acc (Child (A n p)) [] :=
    (hEq n p).trans (acc_child_root_iff (A n p)).symm
  obtain ⟨i,hi⟩ := hp
  obtain ⟨n,hn',hUn⟩ := rankChosen_of_accessible (fun i => A i p) ⟨i,(hL i).mp hi⟩
  refine ⟨n,(hL n).mpr hn'.1,fun m => ⟨?_,?_⟩⟩
  · constructor
    · intro h
      by_contra hm
      exact (mem_iInter.mp h ⟨n,Ne.symm hm⟩) hn'
    · rintro rfl
      exact mem_iInter.mpr fun k hk => k.property (hUn k.val hk)
  · exact ⟨fun h e => h (e.symm ▸ hn'),fun h hn'' => h (hUn m hn'')⟩

#print axioms coanalytic_number_choice_signed
end InvariantsUniversality.CompactIncompatibility.TreeLower.TreeRankReader

-- exact source: IUCompactConflictCoanalyticChoiceCodedStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.TreeRankReader
open Set Function MeasureTheory
open scoped Classical

/-- Transfer signed countable choice through an actual two-way
measurable coding. Analyticity and both signs are retained, also
when the totality promise holds on only some parameters. -/
theorem coanalytic_number_choice_signed_coded
    {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (write : X→Baire) (read : Baire→X) (hw : Measurable write) (hr : Measurable read)
    (hRw : LeftInverse read write)
    (R : ℕ→Set X) (hR : ∀ n, AnalyticSet (R n)ᶜ) :
    ∃ Y N : ℕ→Set X, (∀ n, AnalyticSet (Y n)) ∧ (∀ n, AnalyticSet (N n)) ∧
      ∀ x : X, (∃ n, x∈R n) →
        ∃ n, x∈R n ∧ ∀ m, (x∈Y m ↔ m=n) ∧ (x∈N m ↔ m≠n) := by
  let R' (n : ℕ) := read ⁻¹' R n
  have hA (n) : AnalyticSet (R' n)ᶜ :=
    analytic_measurable_preimage hr (hR n)
  obtain ⟨Y,N,hY,hN,h⟩ := coanalytic_number_choice_signed R' hA
  refine ⟨fun n => write ⁻¹' Y n,fun n => write ⁻¹' N n,
    fun n => analytic_measurable_preimage hw (hY n),fun n => analytic_measurable_preimage hw (hN n),?_⟩
  rintro x ⟨n,hn⟩
  have hk : write x ∈ R' n := by
    change read (write x)∈R n
    rwa [hRw x]
  obtain ⟨i,hi,hSigns⟩ := h (write x) ⟨n,hk⟩
  exact ⟨i,by simpa only [R',mem_preimage,hRw x] using hi,hSigns⟩

/-- Local separation with two analytic signs. At a point not lying in
both analytic sets, a signed separator contains the first and excludes
the second. No global disjointness/domain guard is put into the signs. -/
theorem analytic_binary_choice_separator
    {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (write : X→Baire) (read : Baire→X) (hw : Measurable write) (hr : Measurable read)
    (hRw : LeftInverse read write)
    (A B : Set X) (hA : AnalyticSet A) (hB : AnalyticSet B) :
    ∃ Y N : Set X, AnalyticSet Y ∧ AnalyticSet N ∧
      ∀ x, ¬ (x∈A ∧ x∈B) → (x∈Y ↔ x∉N) ∧ (x∈A → x∈Y) ∧ (x∈B → x∈N) := by
  let R : ℕ→Set X
    | 0 => Bᶜ
    | 1 => Aᶜ
    | _+2 => ∅
  have hR : ∀ n, AnalyticSet (R n)ᶜ := by
    rintro (_ | _ | n)
    · simpa [R] using hB
    · simpa [R] using hA
    · simpa [R] using (MeasurableSet.univ (α:=X)).analyticSet
  obtain ⟨Y,N,hY,hN,h⟩ := coanalytic_number_choice_signed_coded write read hw hr hRw R hR
  refine ⟨Y 0,N 0,hY 0,hN 0,fun x hd => ?_⟩
  have ht : ∃ n, x∈R n := by
    by_cases h : x∈A
    · exact ⟨0,fun hb => hd ⟨h,hb⟩⟩
    · exact ⟨1,h⟩
  obtain ⟨(_ | _ | n),hr',hS⟩ := h x ht
  · have hy := (hS 0).1.mpr rfl
    have hn : x∉N 0 := (hS 0).2.not.mpr (not_not.mpr rfl)
    exact ⟨⟨fun _ => hn,fun _ => hy⟩,fun _ => hy,fun hb => False.elim (hr' hb)⟩
  · have hy := (hS 0).1.not.mpr Nat.zero_ne_one
    have hn := (hS 0).2.mpr Nat.zero_ne_one
    exact ⟨⟨fun hx => False.elim (hy hx),fun hx => False.elim (hx hn)⟩,
      fun ha => False.elim (hr' ha),fun _ => hn⟩
  · exact False.elim hr'

#print axioms coanalytic_number_choice_signed_coded
#print axioms analytic_binary_choice_separator
end InvariantsUniversality.CompactIncompatibility.TreeLower.TreeRankReader

-- exact source: IUCompactConflictFlagIntersectionStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.PairedSeparator
open Set Function

def unpackWitness (q : List ℕ) (i k : ℕ) : List ℕ :=
  List.ofFn (fun j : Fin k => (q[Nat.pair i j.val]?).getD 0)

def ready (i k L : ℕ) : Prop :=
  ∀ j : Fin k, Nat.pair i j.val < L

instance (i k L : ℕ) : Decidable (ready i k L) :=
  inferInstanceAs (Decidable (∀ j : Fin k, Nat.pair i j.val < L))

/-- Check all point and witness prefix tests currently available. A finite
address therefore uses only finitely many oracle queries and no chooser for
an infinite sequence of observation codes. -/
def intersectionFlags (T : ℕ → Flags) : Flags :=
  fun w => decide (∀ i : Fin w.1.length, ∀ k : Fin (w.1.length+1),
    ready i.val k.val w.2.length →
      T i.val (w.1.take k.val,unpackWitness w.2 i.val k.val)=true)

def productWitness (y : ℕ → Baire) : Baire :=
  fun n => y (Nat.unpair n).1 (Nat.unpair n).2

def projectWitness (z : Baire) (i : ℕ) : Baire := fun j => z (Nat.pair i j)

theorem prefixOf_take (x : Baire) (n k : ℕ) (h : k≤n) :
    (prefixOf x n).take k = prefixOf x k := by
  apply List.ext_getElem
  · simp [prefixOf,Nat.min_eq_left h]
  · intro i hi hi'
    simp [prefixOf]

theorem prefixOf_projectWitness (z : Baire) (i k L : ℕ) (h : ready i k L) :
    unpackWitness (prefixOf z L) i k = prefixOf (projectWitness z i) k := by
  apply congrArg List.ofFn
  funext j
  have hj : Nat.pair i j.val < (prefixOf z L).length := by simpa [prefixOf] using h j
  change ((prefixOf z L)[Nat.pair i j.val]?).getD 0 = z (Nat.pair i j.val)
  rw [List.getElem?_eq_getElem hj,Option.getD_some]
  simp [prefixOf]

theorem sufficiently_long_for_witness (i k : ℕ) :
    ∃ L, i<L ∧ k≤L ∧ ready i k L := by
  classical
  let L := i+1+k+((Finset.univ : Finset (Fin k)).sup fun j => Nat.pair i j.val)
  refine ⟨L,by dsimp [L]; omega,by dsimp [L]; omega,?_⟩
  intro j
  have H := Finset.le_sup (f:=fun j : Fin k => Nat.pair i j.val) (Finset.mem_univ j)
  dsimp [L]
  omega

/-- The countable intersection normal form itself is an exact tree
compilation, not a closure fact mediated by a nonuniform analytic
presentation. Inputs may be completely arbitrary Boolean flags. -/
theorem intersectionFlags_project (T : ℕ → Flags) :
    Projection (intersectionFlags T) = ⋂ i, Projection (T i) := by
  classical
  ext x
  constructor
  · rintro ⟨z,hz⟩
    refine mem_iInter.mpr fun i => ⟨projectWitness z i,fun k => ?_⟩
    obtain ⟨L,hi,hk,hR⟩ := sufficiently_long_for_witness i k
    have h1 : i < (prefixOf x L).length := by simpa [prefixOf] using hi
    have h2 : k < (prefixOf x L).length+1 := by simpa [prefixOf] using Nat.lt_succ_of_le hk
    have hA : ∀ (i' : Fin (prefixOf x L).length) (k' : Fin ((prefixOf x L).length+1)),
        ready i'.val k'.val (prefixOf z L).length →
          T i'.val ((prefixOf x L).take k'.val,unpackWitness (prefixOf z L) i'.val k'.val)=true :=
      of_decide_eq_true (hz L)
    have hh := hA ⟨i,h1⟩ ⟨k,h2⟩ (by simpa [prefixOf] using hR)
    change T i ((prefixOf x L).take k,unpackWitness (prefixOf z L) i k)=true at hh
    rwa [prefixOf_take x L k hk,prefixOf_projectWitness z i k L hR] at hh
  · intro h
    choose y hy using fun i => mem_iInter.mp h i
    let z := productWitness y
    refine ⟨z,fun L => decide_eq_true (fun i k hr => ?_)⟩
    have hk : k.val≤L := by simpa [prefixOf] using Nat.le_of_lt_succ k.isLt
    have hr' : ready i.val k.val L := by simpa [prefixOf] using hr
    have he : projectWitness z i.val = y i.val := by
      funext j; simp [z,projectWitness,productWitness]
    rw [prefixOf_take x L k.val hk,prefixOf_projectWitness z i.val k.val L hr',he]
    exact hy i.val k.val

#print axioms intersectionFlags_project
end InvariantsUniversality.CompactIncompatibility.TreeLower.PairedSeparator


-- exact source: IUCompactConflictCompactEnvelopeStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope
open Set Function MeasureTheory TopologicalSpace
open scoped Classical

def boxCutTree (g : ℕ → ℕ) (cut : TreeCode) : TreeCode :=
  fun w => decide (∀ i : Fin w.length, w[i.val]'i.isLt≤g i.val) &&
    decide (∀ j : Fin (w.length+1), cut (w.take j.val)=false)

theorem boxCutTree_prefixClosed (g : ℕ → ℕ) (cut : TreeCode) :
    PrefixClosed (boxCutTree g cut) := by
  intro p q hpq
  simp only [boxCutTree,Bool.and_eq_true,decide_eq_true_eq] at hpq ⊢
  constructor
  · intro i
    have hi : i.val<(p++q).length := by simp only [List.length_append]; omega
    exact (List.getElem_append_left (as:=p) (bs:=q) i.isLt) ▸ hpq.1 ⟨i.val,hi⟩
  · intro j
    have hj : j.val<(p++q).length+1 := by simp only [List.length_append]; omega
    have hx := hpq.2 ⟨j.val,hj⟩
    change cut ((p++q).take j.val)=false at hx
    rw [List.take_append_of_le_length (by omega : j.val≤p.length)] at hx
    exact hx

theorem boxCutTree_finiteBranching (g : ℕ → ℕ) (cut : TreeCode) :
    FiniteBranching (boxCutTree g cut) := by
  intro w
  refine (finite_le_nat (g w.length)).subset ?_
  intro i hi
  change boxCutTree g cut (w++[i])=true at hi
  simp only [boxCutTree,Bool.and_eq_true,decide_eq_true_eq] at hi
  have hL : w.length<(w++[i]).length := by simp
  have h := hi.1 ⟨w.length,hL⟩
  simpa [List.getElem_append_right (by omega : w.length≤w.length)] using h

theorem boxCutTree_onBranch (g : ℕ → ℕ) (cut : TreeCode) (x : Baire) :
    OnBranch (boxCutTree g cut) x ↔ (∀ i, x i≤g i) ∧ ∀ j, cut (prefixOf x j)=false := by
  constructor
  · intro h
    constructor
    · intro i
      have hi := h (i+1)
      simp only [boxCutTree,Bool.and_eq_true,decide_eq_true_eq] at hi
      have hh := (hi.1 ⟨i,by simp [prefixOf]⟩)
      rw [prefixOf_getElem x] at hh
      exact hh
    · intro j
      have hj := h j
      simp only [boxCutTree,Bool.and_eq_true,decide_eq_true_eq] at hj
      have hh := (hj.2 ⟨j,by simp [prefixOf]⟩)
      change cut ((prefixOf x j).take j)=false at hh
      rwa [List.take_of_length_le (by simp [prefixOf] : (prefixOf x j).length≤j)] at hh
  · rintro ⟨hg,hcut⟩ n
    simp only [boxCutTree,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · intro i
      rw [prefixOf_getElem x]
      exact hg i.val
    · intro j
      have hj : j.val≤n := by simpa [prefixOf] using Nat.le_of_lt_succ j.isLt
      rw [PairedSeparator.prefixOf_take _ _ _ hj]
      exact hcut _

/-- On Baire space, the compact sandwich has a concrete finitely
branching prefix-tree code. The inputs are only a coordinate cap and
a set of forbidden cylinders; no compact code is assumed. -/
theorem compact_sandwich_from_caps_and_cut {A P : Set Baire}
    (g : ℕ → ℕ) (cut : TreeCode)
    (hCap : ∀ x ∈ A, ∀ i, x i≤g i)
    (hAvoid : ∀ x ∈ A, ∀ j, cut (prefixOf x j)=false)
    (hCover : ∀ x ∉ P, ∃ j, cut (prefixOf x j)=true) :
    A ⊆ branches (boxCutTree g cut) ∧ branches (boxCutTree g cut) ⊆ P ∧
      IsCompact (branches (boxCutTree g cut)) := by
  refine ⟨fun x hx => (boxCutTree_onBranch g cut x).mpr ⟨hCap x hx,hAvoid x hx⟩,?_ ,
    branches_compact (boxCutTree_prefixClosed g cut) (boxCutTree_finiteBranching g cut)⟩
  intro x hx
  by_contra hn
  obtain ⟨j,hj⟩ := hCover x hn
  have hh := ((boxCutTree_onBranch g cut x).mp hx).2 j
  rw [hj] at hh
  contradiction

variable {Y : Type*} [TopologicalSpace Y]

/-- Kunugui's local closed-cover lemma on the actual Baire source. -/
theorem closed_image_local_in_one {C : Set Baire} (hC : IsClosed C) (hne : C.Nonempty)
    {f : Baire → Y} (hf : Continuous f) (K : ℕ → Set Y)
    (hK : ∀ n, IsClosed (K n)) (hcover : f '' C ⊆ ⋃ n, K n) :
    ∃ x n j, x ∈ C ∧ f '' (C ∩ PiNat.cylinder x j) ⊆ K n := by
  let : Nonempty C := hne.to_subtype
  let : PolishSpace C := hC.polishSpace
  let F (n : ℕ) : Set C := (fun x : C => f x.val) ⁻¹' K n
  have hF (n : ℕ) : IsClosed (F n) := (hK n).preimage (hf.comp continuous_subtype_val)
  have hU : ⋃ n, F n = univ := by
    ext x
    simp only [mem_iUnion,mem_univ,iff_true]
    have hh : f x.val ∈ ⋃ n, K n := hcover ⟨x.val,x.property,rfl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    exact ⟨j,hj⟩
  obtain ⟨n,z,hz⟩ := nonempty_interior_of_iUnion_of_closed hF hU
  obtain ⟨V,hV,hEq⟩ := isOpen_induced_iff.mp (isOpen_interior (s:=F n))
  have hzV : z.val ∈ V := by rw [← mem_preimage,hEq]; exact hz
  obtain ⟨B,⟨x,j,rfl⟩,hzB,hBV⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open hzV hV
  refine ⟨z.val,n,j,z.property,?_⟩
  rintro y ⟨v,⟨hv,hzv⟩,rfl⟩
  have hvx : v ∈ PiNat.cylinder x j := PiNat.mem_cylinder_iff.mpr fun i hi =>
    (PiNat.mem_cylinder_iff.mp hzv i hi).trans (PiNat.mem_cylinder_iff.mp hzB i hi)
  have hvV := hBV hvx
  have hvI : (⟨v,hv⟩ : C) ∈ interior (F n) := hEq ▸ hvV
  have hvF : (⟨v,hv⟩ : C) ∈ F n := interior_subset hvI
  exact hvF

/-- The exact exhaustion reduction of Louveau's argument. Closing
the analytic/effective presentation of the indicated residual image
in a good compact hull is the sole non-topological premise here. -/
theorem closed_residual_exhaustion {C : Set Baire} (hC : IsClosed C)
    {f : Baire → Y} (hf : Continuous f) (K : ℕ → Set Y)
    (hK : ∀ n, IsClosed (K n)) (hCover : f '' C ⊆ ⋃ n, K n)
    (goodCover : Set Y) (U : Set Baire) (hU : IsOpen U)
    (hLocal : ∀ x, x ∈ U ↔ ∃ j, f '' (C ∩ PiNat.cylinder x j) ⊆ goodCover)
    (hHull : ∀ x ∈ C \ U, ∀ j n,
      f '' ((C \ U) ∩ PiNat.cylinder x j) ⊆ K n →
        f '' ((C \ U) ∩ PiNat.cylinder x j) ⊆ goodCover) :
    f '' C ⊆ goodCover := by
  have hCU : C ⊆ U := by
    intro z hz
    by_contra hn
    let D := C \ U
    have hD : IsClosed D := hC.inter hU.isClosed_compl
    have hE : D.Nonempty := ⟨z,hz,hn⟩
    have hCov : f '' D ⊆ ⋃ n, K n := (image_mono sdiff_subset).trans hCover
    obtain ⟨x,n,j,hx,hj⟩ := closed_image_local_in_one hD hE hf K hK hCov
    have hh := hHull x hx j n hj
    apply hx.2
    refine (hLocal x).mpr ⟨j,?_⟩
    rintro y ⟨u,⟨hu,hux⟩,rfl⟩
    by_cases huU : u∈U
    · obtain ⟨k,hk⟩ := (hLocal u).mp huU
      exact hk ⟨u,⟨hu,PiNat.self_mem_cylinder _ _⟩,rfl⟩
    · exact hh ⟨u,⟨⟨hu,huU⟩,hux⟩,rfl⟩
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨j,hj⟩ := (hLocal x).mp (hCU hx)
  exact hj ⟨x,⟨hx,PiNat.self_mem_cylinder _ _⟩,rfl⟩

#print axioms compact_sandwich_from_caps_and_cut
#print axioms closed_image_local_in_one
#print axioms closed_residual_exhaustion
end InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope


-- exact source: IUCompactConflictCompactEnvelopeProjectionStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope
open Set Function MeasureTheory TopologicalSpace
open PairedSeparator
open scoped Classical

local instance : TopologicalSpace (List ℕ) := ⊥
local instance : DiscreteTopology (List ℕ) := ⟨rfl⟩

def pointOf (w : Baire) : Baire := fun i => w (2*i)
def witnessOf (w : Baire) : Baire := fun i => w (2*i+1)

def merge (x y : Baire) : Baire :=
  fun i => if i%2=0 then x (i/2) else y (i/2)

@[simp] theorem pointOf_merge (x y : Baire) : pointOf (merge x y)=x := by
  funext i
  have hEven : 2*i%2=0 := by omega
  have hDiv : 2*i/2=i := by omega
  simp only [pointOf,merge,ite_eq_left hEven,hDiv]

@[simp] theorem witnessOf_merge (x y : Baire) : witnessOf (merge x y)=y := by
  funext i
  have hOdd : (2*i+1)%2≠0 := by omega
  have hDiv : (2*i+1)/2=i := by omega
  simp only [witnessOf,merge,ite_eq_right hOdd,hDiv]

theorem pointOf_continuous : Continuous pointOf :=
  continuous_pi fun _ => continuous_apply _

theorem witnessOf_continuous : Continuous witnessOf :=
  continuous_pi fun _ => continuous_apply _

theorem prefixOf_continuous (n : ℕ) : Continuous (fun x : Baire => prefixOf x n) := by
  rw [continuous_def]
  intro A _
  exact (prefixOf_borel_clopen n A).isOpen

def pairedClosed (T : Flags) : Set Baire :=
  {w | ∀ n, T (prefixOf (pointOf w) n,prefixOf (witnessOf w) n)=true}

theorem pairedClosed_closed (T : Flags) : IsClosed (pairedClosed T) := by
  rw [show pairedClosed T = ⋂ n : ℕ,
    (fun w => (prefixOf (pointOf w) n,prefixOf (witnessOf w) n)) ⁻¹'
    {u | T u=true} by ext w; simp [pairedClosed]]
  exact isClosed_iInter fun n => (isClosed_discrete _).preimage
    (((prefixOf_continuous n).comp pointOf_continuous).prodMk
      ((prefixOf_continuous n).comp witnessOf_continuous))

/-- The original analytic flags themselves already supply a closed
Baire source for the pointwise compact-envelope argument. There is
no closed injective representation premise in this reduction. -/
theorem image_pairedClosed (T : Flags) : pointOf '' pairedClosed T=Projection T := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨witnessOf w,hw⟩
  · rintro ⟨y,hy⟩
    refine ⟨merge x y,?_,pointOf_merge x y⟩
    simpa only [pairedClosed,mem_ofPred_eq,pointOf_merge,witnessOf_merge] using hy

def goodLocal (T : Flags) (A : Set Baire) : Set Baire :=
  {x | ∃ j, pointOf '' (pairedClosed T ∩ PiNat.cylinder x j) ⊆ A}

theorem cylinders_eq_of_mem {x y : Baire} {j : ℕ} (h : y ∈ PiNat.cylinder x j) :
    PiNat.cylinder y j=PiNat.cylinder x j := by
  ext z
  constructor
  · intro hz
    exact PiNat.mem_cylinder_iff.mpr fun i hi =>
      (PiNat.mem_cylinder_iff.mp hz i hi).trans (PiNat.mem_cylinder_iff.mp h i hi)
  · intro hz
    exact PiNat.mem_cylinder_iff.mpr fun i hi =>
      (PiNat.mem_cylinder_iff.mp hz i hi).trans (PiNat.mem_cylinder_iff.mp h i hi).symm

theorem goodLocal_open (T : Flags) (A : Set Baire) : IsOpen (goodLocal T A) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨j,hj⟩
  exact Filter.mem_of_superset
    ((PiNat.isOpen_cylinder (fun _ : ℕ => ℕ) x j).mem_nhds (PiNat.self_mem_cylinder x j))
    (fun y hy => ⟨j,by rwa [cylinders_eq_of_mem hy]⟩)

/-- Specialize the genuine closed-residual argument directly to the
actual flags and their uncompromised first projection. The premise
is a compact-local hull statement, not a full Kσ coverage premise. -/
theorem projection_exhaustion_from_compactLocalHull (T : Flags)
    (K : ℕ → Set Baire) (hK : ∀ n, IsCompact (K n))
    (hCover : Projection T ⊆ ⋃ n, K n) (A : Set Baire)
    (hHull : ∀ x ∈ pairedClosed T \ goodLocal T A, ∀ j n,
      pointOf '' ((pairedClosed T \ goodLocal T A) ∩ PiNat.cylinder x j) ⊆ K n →
        pointOf '' ((pairedClosed T \ goodLocal T A) ∩ PiNat.cylinder x j) ⊆ A) :
    Projection T ⊆ A := by
  rw [← image_pairedClosed T]
  apply closed_residual_exhaustion (pairedClosed_closed T) pointOf_continuous K
    (fun n => (hK n).isClosed) _ A (goodLocal T A) (goodLocal_open T A) (fun _ => Iff.rfl) hHull
  rw [image_pairedClosed]
  exact hCover

#print axioms pairedClosed_closed
#print axioms image_pairedClosed
#print axioms projection_exhaustion_from_compactLocalHull
end InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope


-- exact source: IUCompactConflictSignedCoordinateCapsStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope
open Set Function TopologicalSpace MeasureTheory TreeRankReader
open scoped Classical

def writeNatTail (x : Baire×ℕ) : Baire
  | 0 => x.2
  | i+1 => x.1 i

def readNatTail (x : Baire) : Baire×ℕ := (fun i => x (i+1),x 0)

theorem writeNatTail_continuous : Continuous writeNatTail := by
  apply continuous_pi
  rintro (_ | i)
  · exact continuous_snd
  · exact (continuous_apply i).comp continuous_fst

theorem readNatTail_continuous : Continuous readNatTail :=
  (continuous_pi fun _ => continuous_apply _).prodMk (continuous_apply 0)

theorem read_writeNatTail : LeftInverse readNatTail writeNatTail := fun _ => rfl

def writeBairePair (x : Baire×Baire) : Baire := merge x.1 x.2
def readBairePair (x : Baire) : Baire×Baire := (pointOf x,witnessOf x)

theorem writeBairePair_continuous : Continuous writeBairePair := by
  apply continuous_pi
  intro i
  by_cases hi : i%2=0
  · simpa only [writeBairePair,merge,Function.comp_def,ite_eq_left hi] using
      (continuous_apply (i/2)).comp (continuous_fst : Continuous (Prod.fst : Baire×Baire→Baire))
  · simpa only [writeBairePair,merge,Function.comp_def,ite_eq_right hi] using
      (continuous_apply (i/2)).comp (continuous_snd : Continuous (Prod.snd : Baire×Baire→Baire))

theorem readBairePair_continuous : Continuous readBairePair :=
  pointOf_continuous.prodMk witnessOf_continuous

theorem read_writeBairePair : LeftInverse readBairePair writeBairePair := by
  rintro ⟨u,v⟩
  simp [readBairePair,writeBairePair]

theorem measurable_readDynamic :
    Measurable (fun x : Baire×ℕ => x.1 x.2) := by
  apply measurable_to_countable'
  intro d
  change MeasurableSet {x : Baire×ℕ | x.1 x.2=d}
  rw [show {x : Baire×ℕ | x.1 x.2=d} =
    ⋃ i : ℕ, {x | x.2=i} ∩ {x | x.1 i=d} by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun h=>⟨_,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩]
  exact MeasurableSet.iUnion fun i =>
    (measurableSet_eq_fun (measurable_snd : Measurable (Prod.snd : Baire×ℕ→ℕ)) measurable_const).inter
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_const)

/-- The actual coordinate bounds can be chosen with joint analytic
success and rejection signs, without using the particular enclosing
compactum as an oracle. -/
theorem signed_coordinate_caps (A : Set (Baire×Baire)) (hA : AnalyticSet A) :
    ∃ Y N : ℕ→Set (Baire×ℕ), (∀ d, AnalyticSet (Y d)) ∧ (∀ d, AnalyticSet (N d)) ∧
      ∀ p i, (∃ d, ∀ z, (p,z)∈A → z i≤d) →
        ∃ d, (∀ z, (p,z)∈A → z i≤d) ∧
          ∀ e, ((p,i)∈Y e ↔ e=d) ∧ ((p,i)∈N e ↔ e≠d) := by
  let R (d : ℕ) : Set (Baire×ℕ) := {x | ∀ z, (x.1,z)∈A → z x.2≤d}
  have hR (d : ℕ) : AnalyticSet (R d)ᶜ := by
    let S : Set ((Baire×ℕ)×Baire) := {x | (x.1.1,x.2)∈A ∧ ¬ x.2 x.1.2≤d}
    have hm : Measurable (fun x : (Baire×ℕ)×Baire => x.2 x.1.2) :=
      measurable_readDynamic.comp (measurable_snd.prodMk measurable_fst.snd)
    have hs : AnalyticSet S :=
      InvariantsUniversality.HKLColoring.analytic_inter
        (hA.preimage (continuous_fst.fst.prodMk continuous_snd))
        ((hm ((Set.to_countable ({k : ℕ | ¬ k≤d})).measurableSet)).analyticSet)
    convert hs.image_of_continuous continuous_fst using 1
    ext x
    simp [R,S,not_forall,imp_iff_not_or]
  obtain ⟨Y,N,hY,hN,h⟩ := coanalytic_number_choice_signed_coded writeNatTail readNatTail
    writeNatTail_continuous.measurable readNatTail_continuous.measurable read_writeNatTail R hR
  exact ⟨Y,N,hY,hN,fun p i => h (p,i)⟩

#print axioms signed_coordinate_caps
end InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope

-- exact source: IUCompactConflictSignedCylinderCutStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope
open Set Function TopologicalSpace MeasureTheory TreeRankReader
open InvariantsUniversality.HKLColoring (analytic_inter)
open scoped Classical

theorem realizes_fixed_word_borel (w : List ℕ) : MeasurableSet {z : Baire | realizes w z} := by
  rw [show {z : Baire | realizes w z} = ⋂ i : Fin w.length, {z | z i=w[i.val]?.getD 0} by
    ext z
    simp only [mem_ofPred_eq,mem_iInter,realizes,Fin.forall_iff]]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i.val)
    (measurableSet_singleton _)

theorem realizes_numeric_word_borel :
    MeasurableSet {x : ℕ×Baire | realizes (wordAt x.1) x.2} := by
  rw [show {x : ℕ×Baire | realizes (wordAt x.1) x.2} =
    ⋃ n, {x | x.1=n} ∩ {x | realizes (wordAt n) x.2} by
      ext x
      simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
      exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩]
  exact MeasurableSet.iUnion fun n => (measurable_fst (measurableSet_singleton n)).inter
    (measurable_snd (realizes_fixed_word_borel _))

theorem realizes_prefix_pair_borel (d : ℕ) :
    MeasurableSet {x : Baire×Baire | realizes (prefixOf x.1 d) x.2} := by
  rw [show {x : Baire×Baire | realizes (prefixOf x.1 d) x.2} =
    ⋂ i : Fin d, {x | x.2 i=x.1 i} by
      ext x
      simp [realizes_prefix,Fin.forall_iff]]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun
    ((measurable_pi_apply i.val).comp measurable_snd)
    ((measurable_pi_apply i.val).comp measurable_fst)

def NoHitPrefix (A : Set (Baire×Baire)) (x : Baire×Baire) (d : ℕ) : Prop :=
  ∀ a, (x.1,a)∈A → ¬ realizes (prefixOf x.2 d) a

theorem notNoHitPrefix_analytic (A : Set (Baire×Baire)) (hA : AnalyticSet A) (d : ℕ) :
    AnalyticSet {x : Baire×Baire | ¬ NoHitPrefix A x d} := by
  have pB : PolishSpace Baire := inferInstance
  have pBB : PolishSpace (Baire×Baire) := by
    constructor
  have : PolishSpace ((Baire×Baire)×Baire) := by
    constructor
  let S : Set ((Baire×Baire)×Baire) := {x | (x.1.1,x.2)∈A ∧ realizes (prefixOf x.1.2 d) x.2}
  have hB : AnalyticSet S := analytic_inter (hA.preimage (continuous_fst.fst.prodMk continuous_snd))
    ((((measurable_fst.snd.prodMk measurable_snd)
      (realizes_prefix_pair_borel d))).analyticSet)
  convert hB.image_of_continuous continuous_fst using 1
  ext x
  simp [NoHitPrefix,S,not_forall]

/-- Joint analytic cut signs for the genuine compact-sandwich argument.
The chosen prefix of an outsider may depend on that outsider. The
catalog of accepted prefixes remains uniform over the external p,
and never reads an enclosing compactum as another input real. -/
theorem signed_compact_cylinder_cut (A N : Set (Baire×Baire))
    (hA : AnalyticSet A) (hN : AnalyticSet N) :
    ∃ Yes No : Set (Baire×ℕ), AnalyticSet Yes ∧ AnalyticSet No ∧
      ∀ (p : Baire) (K : Set Baire), IsCompact K →
        (∀ z, (p,z)∈A → z∈K) → (∀ z, (p,z)∈N → z∉K) →
        (∀ n, (p,n)∈Yes ↔ (p,n)∉No) ∧
        (∀ z, (p,z)∈A → ∀ k, (p,Encodable.encode (prefixOf z k))∈No) ∧
        (∀ z, (p,z)∈N → ∃ k, (p,Encodable.encode (prefixOf z k))∈Yes) := by
  let R (d : ℕ) : Set (Baire×Baire) := {x | x∉N ∨ NoHitPrefix A x d}
  have hR (d : ℕ) : AnalyticSet (R d)ᶜ := by
    convert analytic_inter hN (notNoHitPrefix_analytic A hA d) using 1
    ext x
    simp [R]
  obtain ⟨P,_,hP,_,hChoice⟩ := coanalytic_number_choice_signed_coded
    writeBairePair readBairePair writeBairePair_continuous.measurable
    readBairePair_continuous.measurable read_writeBairePair R hR
  let U : Set ((Baire×ℕ)×Baire) :=
    {x | (x.1.1,x.2)∈N ∧ realizes (wordAt x.1.2) x.2 ∧
      (x.1.1,x.2) ∈ P (wordAt x.1.2).length}
  let V : Set ((Baire×ℕ)×Baire) :=
    {x | (x.1.1,x.2)∈A ∧ realizes (wordAt x.1.2) x.2}
  let u := Prod.fst '' U
  let v := Prod.fst '' V
  have hNbr : AnalyticSet {x : (Baire×ℕ)×Baire | realizes (wordAt x.1.2) x.2} :=
    ((measurable_fst.snd.prodMk measurable_snd) realizes_numeric_word_borel).analyticSet
  have hIndex : AnalyticSet {x : (Baire×ℕ)×Baire |
      (x.1.1,x.2) ∈ P (wordAt x.1.2).length} := by
    rw [show {x : (Baire×ℕ)×Baire | (x.1.1,x.2) ∈ P (wordAt x.1.2).length} =
      ⋃ i : ℕ, {x | x.1.2=i} ∩ {x | (x.1.1,x.2)∈P (wordAt i).length} by
        ext x
        simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
        exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩]
    exact AnalyticSet.iUnion fun i => analytic_inter
      ((measurable_fst.snd (measurableSet_singleton i)).analyticSet)
      ((hP _).preimage (continuous_fst.fst.prodMk continuous_snd))
  have hu : AnalyticSet u :=
    (analytic_inter (hN.preimage (continuous_fst.fst.prodMk continuous_snd))
      (analytic_inter hNbr hIndex)).image_of_continuous continuous_fst
  have hv : AnalyticSet v :=
    (analytic_inter (hA.preimage (continuous_fst.fst.prodMk continuous_snd)) hNbr).image_of_continuous continuous_fst
  obtain ⟨Yes,No,hYes,hNo,hsep⟩ := analytic_binary_choice_separator writeNatTail readNatTail
    writeNatTail_continuous.measurable readNatTail_continuous.measurable read_writeNatTail u v hu hv
  refine ⟨Yes,No,hYes,hNo,fun p K hK hAK hNK => ?_⟩
  have ht (z : Baire) : ∃ d, (p,z)∈R d := by
    by_cases hz : (p,z)∈N
    · obtain ⟨B,⟨x,k,rfl⟩,hZ,hB⟩ :=
        (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open
          (hNK z hz) hK.isClosed.isOpen_compl
      refine ⟨k,Or.inr (fun a ha hn => ?_)⟩
      apply hB _ (hAK a ha)
      exact PiNat.mem_cylinder_iff.mpr fun i hi =>
        ((realizes_prefix z a k).mp hn i hi).trans ((PiNat.mem_cylinder_iff.mp hZ) i hi)
    · exact ⟨0,Or.inl hz⟩
  have hDis (i : ℕ) : ¬ ((p,i)∈u ∧ (p,i)∈v) := by
    rintro ⟨⟨⟨⟨p',i'⟩,z⟩,⟨hz,hw,hSelect⟩,huEq⟩,
      ⟨⟨⟨p'',i''⟩,a⟩,⟨ha,haW⟩,hvEq⟩⟩
    change (p',i')=(p,i) at huEq
    change (p'',i'')=(p,i) at hvEq
    obtain ⟨hup,hui⟩ := Prod.mk.inj huEq
    obtain ⟨hvp,hvi⟩ := Prod.mk.inj hvEq
    subst p'; subst i'; subst p''; subst i''
    obtain ⟨k,hk,hSigns⟩ := hChoice (p,z) (ht z)
    have hr : (wordAt i).length=k := (hSigns _).1.mp hSelect
    have hAvoid : NoHitPrefix A (p,z) k := hk.resolve_left (not_not.mpr hz)
    have hMatch : realizes (prefixOf z k) a := (realizes_prefix z a k).mpr fun j hj =>
      (haW j (hr.symm ▸ hj)).trans (hw j (hr.symm ▸ hj)).symm
    exact hAvoid a ha hMatch
  refine ⟨fun i => (hsep _ (hDis i)).1,?_ ,?_⟩
  · intro z hz k
    apply (hsep _ (hDis _)).2.2
    refine ⟨((p,Encodable.encode (prefixOf z k)),z),⟨hz,?_⟩,rfl⟩
    simpa only [wordAt,Encodable.encodek,Option.getD_some] using
      (realizes_prefix z z k).mpr (fun _ _ => rfl)
  · intro z hz
    obtain ⟨k,hk,hSigns⟩ := hChoice (p,z) (ht z)
    refine ⟨k,(hsep _ (hDis _)).2.1 ?_⟩
    refine ⟨((p,Encodable.encode (prefixOf z k)),z),⟨hz,?_ ,?_⟩,rfl⟩
    · simpa only [wordAt,Encodable.encodek,Option.getD_some] using
        (realizes_prefix z z k).mpr (fun _ _ => rfl)
    · simpa only [wordAt,Encodable.encodek,Option.getD_some,prefixOf,List.length_ofFn] using
        (hSigns k).1.mpr rfl

#print axioms signed_compact_cylinder_cut
end InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope

-- exact source: IUCompactConflictFlagAddressStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.PairedSeparator
open Set Function

def readAddresses (f : ℕ → ℕ) (p : List ℕ) (k : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin k => (p[f i.val]?).getD 0)

def available (f : ℕ → ℕ) (k n : ℕ) : Prop :=
  ∀ j : Fin k, f j.val < n

instance (f : ℕ → ℕ) (k n : ℕ) : Decidable (available f k n) :=
  inferInstanceAs (Decidable (∀ j : Fin k, f j.val < n))

def addressPullbackFlags (f : ℕ → ℕ) (T : Flags) : Flags :=
  fun w => decide (∀ k : Fin (w.2.length+1),
    available f k.val w.1.length → T (readAddresses f w.1 k.val,w.2.take k.val)=true)

theorem address_prefix_exact (f : ℕ → ℕ) (x : Baire) (k n : ℕ) (h : available f k n) :
    readAddresses f (prefixOf x n) k = prefixOf (x ∘ f) k := by
  apply congrArg List.ofFn
  funext j
  have hj : f j.val < (prefixOf x n).length := by simpa [prefixOf] using h j
  change ((prefixOf x n)[f j.val]?).getD 0 = x (f j.val)
  rw [List.getElem?_eq_getElem hj,Option.getD_some]
  simp [prefixOf]

/-- Exact pullback along a coordinate reader. Retiming is by the finite
availability condition, not by assuming the reader is length-preserving. -/
theorem addressPullbackFlags_project (f : ℕ → ℕ) (T : Flags) :
    Projection (addressPullbackFlags f T) = (fun x : Baire => x ∘ f) ⁻¹' Projection T := by
  classical
  ext x
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y,fun k => ?_⟩
    let n := k+1+((Finset.univ : Finset (Fin k)).sup fun j => f j.val)
    have hk : k≤n := by dsimp [n]; omega
    have hf : available f k n := by
      intro j
      have hj := Finset.le_sup (f:=fun j : Fin k => f j.val) (Finset.mem_univ j)
      dsimp [n]; omega
    have hh : ∀ k' : Fin ((prefixOf y n).length+1), available f k'.val (prefixOf x n).length →
        T (readAddresses f (prefixOf x n) k'.val,(prefixOf y n).take k'.val)=true :=
      of_decide_eq_true (hy n)
    have h := hh ⟨k,by simpa [prefixOf] using Nat.lt_succ_of_le hk⟩
      (by simpa [prefixOf] using hf)
    change T (readAddresses f (prefixOf x n) k,(prefixOf y n).take k)=true at h
    rwa [address_prefix_exact _ _ _ _ hf,prefixOf_take _ _ _ hk] at h
  · rintro ⟨y,hy⟩
    refine ⟨y,fun n => decide_eq_true (fun k hk => ?_)⟩
    have hk' : k.val≤n := by simpa [prefixOf] using Nat.le_of_lt_succ k.isLt
    have hf : available f k.val n := by simpa [prefixOf] using hk
    rw [address_prefix_exact _ _ _ _ hf,prefixOf_take _ _ _ hk']
    exact hy k.val

def indexedUnionFlags (T : ℕ → Flags) : Flags
  | (_,[]) => true
  | (p,i::q) => T i (p.take q.length,q)

def witnessTail (z : Baire) : Baire := fun j => z (j+1)

def witnessCons (i : ℕ) (z : Baire) : Baire
  | 0 => i
  | j+1 => z j

theorem prefixOf_tail (z : Baire) (n : ℕ) :
    prefixOf z (n+1) = z 0 :: prefixOf (witnessTail z) n := by
  simp [prefixOf,witnessTail,List.ofFn_succ]

theorem tailOf_cons (i : ℕ) (z : Baire) : witnessTail (witnessCons i z) = z := rfl

theorem indexedUnionFlags_project (T : ℕ → Flags) :
    Projection (indexedUnionFlags T) = ⋃ i, Projection (T i) := by
  ext x
  constructor
  · rintro ⟨y,hy⟩
    refine mem_iUnion.mpr ⟨y 0,witnessTail y,fun k => ?_⟩
    have h := hy (k+1)
    rw [prefixOf_tail y k] at h
    change T (y 0) ((prefixOf x (k+1)).take (prefixOf (witnessTail y) k).length,
      prefixOf (witnessTail y) k)=true at h
    rw [show (prefixOf (witnessTail y) k).length=k by simp [prefixOf],
      prefixOf_take x (k+1) k (by omega)] at h
    exact h
  · intro h
    obtain ⟨i,y,hy⟩ := mem_iUnion.mp h
    refine ⟨witnessCons i y,?_⟩
    rintro (_ | n)
    · rfl
    · rw [prefixOf_tail (witnessCons i y) n]
      change T i ((prefixOf x (n+1)).take (prefixOf (witnessTail (witnessCons i y)) n).length,
        prefixOf (witnessTail (witnessCons i y)) n)=true
      rw [tailOf_cons,show (prefixOf y n).length=n by simp [prefixOf],prefixOf_take x (n+1) n (by omega)]
      exact hy n

#print axioms addressPullbackFlags_project
#print axioms indexedUnionFlags_project
end InvariantsUniversality.CompactIncompatibility.TreeLower.PairedSeparator


-- exact source: IUCompactConflictCompactPruneStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope
open Set MeasureTheory
open scoped Classical

def UnboundedAbove (T : TreeCode) (w : List ℕ) : Prop :=
  ∀ n, ∃ v : List ℕ, v.length=n ∧ T (w++v)=true

noncomputable def pruneCompactTree (T : TreeCode) : TreeCode :=
  fun w => decide (UnboundedAbove T w)

theorem pruneCompactTree_exact (T : TreeCode) (w : List ℕ) :
    pruneCompactTree T w=true ↔ UnboundedAbove T w :=
  Iff.of_eq decide_eq_true_eq

theorem pruneCompactTree_subset (T : TreeCode) (w : List ℕ) (h : pruneCompactTree T w=true) :
    T w=true := by
  obtain ⟨v,hv,ht⟩ := (pruneCompactTree_exact T w).mp h 0
  rw [List.length_eq_zero_iff.mp hv,List.append_nil] at ht
  exact ht

theorem pruneCompactTree_prefix (T : TreeCode) (hp : PrefixClosed T) :
    PrefixClosed (pruneCompactTree T) := by
  intro w a h
  apply (pruneCompactTree_exact T w).mpr
  intro n
  obtain ⟨v,hv,hT⟩ := (pruneCompactTree_exact T (w++a)).mp h n
  have hL : n≤(a++v).length := by simp [hv]
  refine ⟨(a++v).take n,by simp only [List.length_take,Nat.min_eq_left hL],?_⟩
  apply hp (w++(a++v).take n) ((a++v).drop n)
  rw [List.append_assoc,List.take_append_drop,←List.append_assoc]
  exact hT

def subtreeAt (T : TreeCode) (w : List ℕ) : TreeCode := fun v => T (w++v)

theorem subtreeAt_prefix {T : TreeCode} (hp : PrefixClosed T) (w : List ℕ) :
    PrefixClosed (subtreeAt T w) := by
  intro a b h
  exact hp (w++a) b (List.append_assoc w a b ▸ h)

theorem subtreeAt_finiteBranching {T : TreeCode} (hf : FiniteBranching T) (w : List ℕ) :
    FiniteBranching (subtreeAt T w) := by
  intro a
  simpa only [subtreeAt,List.append_assoc] using hf (w++a)

theorem unboundedAbove_branch {T : TreeCode} (hp : PrefixClosed T) (hf : FiniteBranching T)
    {w : List ℕ} (h : UnboundedAbove T w) :
    ∃ x : Baire, OnBranch (subtreeAt T w) x :=
  (branch_iff_nodes_all_levels (subtreeAt_prefix hp w) (subtreeAt_finiteBranching hf w)).mpr h

theorem pruneCompactTree_pruned {T : TreeCode} (hp : PrefixClosed T) (hf : FiniteBranching T) :
    SyntacticallyPruned (pruneCompactTree T) := by
  intro w hw
  obtain ⟨x,hx⟩ := unboundedAbove_branch hp hf ((pruneCompactTree_exact T w).mp hw)
  refine ⟨x 0,(pruneCompactTree_exact T (w++[x 0])).mpr fun n => ?_⟩
  refine ⟨prefixOf (PairedSeparator.witnessTail x) n,by simp [prefixOf],?_⟩
  have h := hx (n+1)
  change T (w++prefixOf x (n+1))=true at h
  rw [PairedSeparator.prefixOf_tail] at h
  simpa only [List.append_assoc,List.singleton_append] using h

theorem pruneCompactTree_good {T : TreeCode} (hp : PrefixClosed T) (hf : FiniteBranching T) :
    GoodCompactTree (pruneCompactTree T) := by
  exact ⟨pruneCompactTree_prefix T hp,fun w => (hf w).subset
    (fun a h => pruneCompactTree_subset T (w++[a]) h),pruneCompactTree_pruned hp hf⟩

/-- Both directions are literal, including an empty tree. Pruning
only tests the existence of a finite extension at each depth. -/
theorem pruneCompactTree_body (T : TreeCode) : branches (pruneCompactTree T)=branches T := by
  ext x
  change (∀ i, pruneCompactTree T (prefixOf x i)=true) ↔ (∀ i, T (prefixOf x i)=true)
  constructor
  · exact fun h i => pruneCompactTree_subset T _ (h i)
  · intro h i
    apply (pruneCompactTree_exact T (prefixOf x i)).mpr
    intro n
    let w := prefixOf x (i+n)
    have hL : (w.drop i).length=n := by simp [w,prefixOf]
    refine ⟨w.drop i,hL,?_⟩
    have hW : w.take i=prefixOf x i := PairedSeparator.prefixOf_take x (i+n) i (by omega)
    rw [←hW,List.take_append_drop]
    exact h (i+n)

theorem pruneCompactTree_borel : Measurable pruneCompactTree := by
  apply measurable_pi_iff.mpr
  intro w
  apply measurable_to_countable'
  intro b
  have h : MeasurableSet {T : TreeCode | UnboundedAbove T w} := by
    rw [show {T : TreeCode | UnboundedAbove T w} =
      ⋂ n : ℕ, ⋃ v : List ℕ, {T : TreeCode | v.length=n ∧ T (w++v)=true} by
        ext T; simp [UnboundedAbove]]
    have hBit (v : List ℕ) : MeasurableSet {T : TreeCode | T (w++v)=true} := by
      change MeasurableSet ((fun T : TreeCode => T (w++v)) ⁻¹' ({true}:Set Bool))
      exact (measurable_pi_apply (w++v)) (measurableSet_singleton true)
    exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun v =>
      (MeasurableSet.const _).inter (hBit v)
  cases b
  · exact h.compl.congr (by
      ext T
      change ¬ UnboundedAbove T w ↔ pruneCompactTree T w=false
      rw [←pruneCompactTree_exact]
      cases pruneCompactTree T w <;> simp)
  · exact h.congr (by
      ext T; exact (pruneCompactTree_exact T w).symm)

#print axioms pruneCompactTree_good
#print axioms pruneCompactTree_body
#print axioms pruneCompactTree_borel
end InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope


-- exact source: IUCompactConflictSignedCompactTreeStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope
open Set Function TopologicalSpace MeasureTheory TreeRankReader
open InvariantsUniversality.HKLColoring (analytic_inter)
open scoped Classical

theorem analytic_all_countable {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {ι : Type*} [Countable ι] [Nonempty ι] (R : ι→X→Prop)
    (hR : ∀ i, AnalyticSet {x | R i x}) : AnalyticSet {x | ∀ i, R i x} := by
  convert AnalyticSet.iInter hR using 1
  ext x
  simp

theorem analytic_some_countable {X : Type*} [TopologicalSpace X] {ι : Type*} [Countable ι]
    (R : ι→X→Prop) (hR : ∀ i, AnalyticSet {x | R i x}) : AnalyticSet {x | ∃ i, R i x} := by
  convert AnalyticSet.iUnion hR using 1
  ext x
  simp

theorem analytic_guard_const {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : X→Prop} (hR : AnalyticSet {x | R x}) (g : Prop) :
    AnalyticSet {x | g → R x} ∧ AnalyticSet {x | g ∧ R x} := by
  by_cases hg : g
  · simpa only [hg,true_implies,true_and] using And.intro hR hR
  · simpa only [hg,false_implies,false_and,Set.ofPred_true,Set.ofPred_false] using
      And.intro (MeasurableSet.univ (α:=X)).analyticSet (analyticSet_empty (α:=X))

/-- All finite-word tests and the pruning step have joint analytic
signs. Choice of an enclosing compactum is not used in the definitions
of the two sets; it only proves their correctness on the named fiber. -/
theorem signed_compact_tree (A N : Set (Baire×Baire)) (hA : AnalyticSet A) (hN : AnalyticSet N) :
    ∃ Y D : List ℕ→Set Baire, (∀ w, AnalyticSet (Y w)) ∧ (∀ w, AnalyticSet (D w)) ∧
      ∀ (p : Baire) (K : Set Baire), IsCompact K → (∀ z, (p,z)∈A → z∈K) →
        (∀ z, (p,z)∈N → z∉K) →
        ∃ T : TreeCode, GoodCompactTree T ∧ (∀ z, (p,z)∈A → z∈branches T) ∧
          (∀ z, (p,z)∈N → z∉branches T) ∧
          ∀ w, (p∈Y w ↔ T w=true) ∧ (p∈D w ↔ T w=false) := by
  obtain ⟨C,_,hC,_,hCap⟩ := signed_coordinate_caps A hA
  obtain ⟨Yes,No,hYes,hNo,hCut⟩ := signed_compact_cylinder_cut A N hA hN
  let G (w : List ℕ) : Set Baire := {p |
    (∀ i < w.length, ∃ d, (p,i)∈C d ∧ w[i]?.getD 0≤d) ∧
    ∀ j ≤ w.length, (p,Encodable.encode (w.take j))∈No}
  let B (w : List ℕ) : Set Baire := {p |
    (∃ i < w.length, ∃ d, (p,i)∈C d ∧ ¬ w[i]?.getD 0≤d) ∨
    ∃ j ≤ w.length, (p,Encodable.encode (w.take j))∈Yes}
  have hC' (i d : ℕ) : AnalyticSet {p : Baire | (p,i)∈C d} :=
    (hC d).preimage (continuous_id.prodMk continuous_const)
  have hYes' (i : ℕ) : AnalyticSet {p : Baire | (p,i)∈Yes} :=
    hYes.preimage (continuous_id.prodMk continuous_const)
  have hNo' (i : ℕ) : AnalyticSet {p : Baire | (p,i)∈No} :=
    hNo.preimage (continuous_id.prodMk continuous_const)
  have hCG (i d : ℕ) (test : Prop) : AnalyticSet {p : Baire | (p,i)∈C d ∧ test} := by
    convert (analytic_guard_const (hC' i d) test).2 using 1
    ext p
    exact and_comm
  have hG (w) : AnalyticSet (G w) :=
    analytic_inter
      (analytic_all_countable _ fun i =>
        (analytic_guard_const (analytic_some_countable _ fun d =>
          hCG i d (w[i]?.getD 0≤d))
          (i<w.length)).1)
      (analytic_all_countable _ fun j => (analytic_guard_const (hNo' _) (j≤w.length)).1)
  have hB (w) : AnalyticSet (B w) :=
    analytic_union_exact
      (analytic_some_countable _ fun i =>
        (analytic_guard_const (analytic_some_countable _ fun d =>
          hCG i d (¬ w[i]?.getD 0≤d))
          (i<w.length)).2)
      (analytic_some_countable _ fun j => (analytic_guard_const (hYes' _) (j≤w.length)).2)
  let Y (w : List ℕ) : Set Baire := {p | ∀ n, ∃ v : List ℕ, v.length=n ∧ p∈G (w++v)}
  let D (w : List ℕ) : Set Baire := {p | ∃ n, ∀ v : List ℕ, v.length=n → p∈B (w++v)}
  have hY (w) : AnalyticSet (Y w) :=
    analytic_all_countable _ fun n => analytic_some_countable _ fun v =>
      (analytic_guard_const (hG _) (v.length=n)).2
  have hD (w) : AnalyticSet (D w) :=
    analytic_some_countable _ fun n => analytic_all_countable _ fun v =>
      (analytic_guard_const (hB _) (v.length=n)).1
  refine ⟨Y,D,hY,hD,fun p K hK hAK hNK => ?_⟩
  have hBound (i : ℕ) : ∃ d, ∀ z, (p,z)∈A → z i≤d := by
    have hF := isCompact_iff_finite.mp (hK.image (continuous_apply i))
    obtain ⟨d,hd⟩ := hF.bddAbove
    exact ⟨d,fun z hz => hd ⟨z,hAK z hz,rfl⟩⟩
  choose g hg using fun i => hCap p i (hBound i)
  obtain ⟨hComp,hAvoid,hCover⟩ := hCut p K hK hAK hNK
  let cut : TreeCode := fun w => decide ((p,Encodable.encode w)∈Yes)
  have hCutYes (w) : cut w=true ↔ (p,Encodable.encode w)∈Yes :=
    ⟨of_decide_eq_true,decide_eq_true⟩
  have hCutNo (w) : cut w=false ↔ (p,Encodable.encode w)∈No := by
    rw [← Bool.not_eq_true,hCutYes,hComp,not_not]
  let R := boxCutTree g cut
  have hG' (w) : p∈G w ↔ R w=true := by
    simp only [G,mem_ofPred_eq,R,boxCutTree,Bool.and_eq_true,decide_eq_true_eq,
      hCutNo,Fin.forall_iff,Nat.lt_succ_iff]
    apply and_congr_left
    intro _
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    constructor
    · rintro ⟨d,hd,hbound⟩
      rw [List.getElem?_eq_getElem hi,Option.getD_some,((hg i).2 d).1.mp hd] at hbound
      exact hbound
    · intro hb
      refine ⟨g i,((hg i).2 (g i)).1.mpr rfl,?_⟩
      simpa only [List.getElem?_eq_getElem hi,Option.getD_some] using hb
  have hB' (w) : p∈B w ↔ R w=false := by
    rw [← Bool.not_eq_true,← hG' w]
    have alt (i : ℕ) : (∃ d, (p,i)∈C d ∧ ¬ w[i]?.getD 0≤d) ↔
        ¬ ∃ d, (p,i)∈C d ∧ w[i]?.getD 0≤d := by
      constructor
      · rintro ⟨d,hd,hbad⟩ ⟨d',hd',hgood⟩
        rw [((hg i).2 d').1.mp hd',← ((hg i).2 d).1.mp hd] at hgood
        exact hbad hgood
      · intro hn
        have hp := ((hg i).2 (g i)).1.mpr rfl
        exact ⟨g i,hp,fun h => hn ⟨_,hp,h⟩⟩
    change ((∃ i < w.length, ∃ d, (p,i)∈C d ∧ ¬ w[i]?.getD 0≤d) ∨
      ∃ j ≤ w.length, (p,Encodable.encode (w.take j))∈Yes) ↔
      ¬ ((∀ i < w.length, ∃ d, (p,i)∈C d ∧ w[i]?.getD 0≤d) ∧
        ∀ j ≤ w.length, (p,Encodable.encode (w.take j))∈No)
    constructor
    · rintro (⟨i,hi,h⟩ | ⟨j,hj,h⟩) ⟨h₁,h₂⟩
      · exact (alt i).mp h (h₁ i hi)
      · exact (hComp _).mp h (h₂ j hj)
    · intro h
      rcases not_and_or.mp h with h₁ | h₂
      · obtain ⟨i,h⟩ := not_forall.mp h₁
        exact Or.inl ⟨i,(not_imp.mp h).1,(alt i).mpr (not_imp.mp h).2⟩
      · obtain ⟨j,h⟩ := not_forall.mp h₂
        exact Or.inr ⟨j,(not_imp.mp h).1,(hComp _).mpr (not_imp.mp h).2⟩
  let T := pruneCompactTree R
  have hSand := compact_sandwich_from_caps_and_cut (A:={z | (p,z)∈A}) (P:={z | (p,z)∉N})
    g cut (fun z hz i => (hg i).1 z hz)
    (fun z hz j => (hCutNo _).mpr (hAvoid z hz j))
    (fun z hz => by obtain ⟨k,hk⟩ := hCover z (not_not.mp hz); exact ⟨k,(hCutYes _).mpr hk⟩)
  refine ⟨T,pruneCompactTree_good (boxCutTree_prefixClosed g cut) (boxCutTree_finiteBranching g cut),
    ?_,?_,?_⟩
  · intro z hz
    exact (pruneCompactTree_body R).symm ▸ hSand.1 hz
  · intro z hz hBz
    exact hSand.2.1 (pruneCompactTree_body R ▸ hBz) hz
  · intro w
    have hy : p∈Y w ↔ T w=true := by
      simp only [Y,T,mem_ofPred_eq,pruneCompactTree_exact,UnboundedAbove,hG']
    have hd : p∈D w ↔ T w=false := by
      rw [← Bool.not_eq_true,show T w=true ↔ UnboundedAbove R w from pruneCompactTree_exact R w]
      change (∃ n, ∀ v : List ℕ, v.length=n → p∈B (w++v)) ↔
        ¬ ∀ n, ∃ v : List ℕ, v.length=n ∧ R (w++v)=true
      constructor
      · rintro ⟨n,hn⟩ hAll
        obtain ⟨v,hv,hr⟩ := hAll n
        exact (Bool.not_eq_true _).mpr ((hB' _).mp (hn v hv)) hr
      · intro hn
        obtain ⟨n,hh⟩ := not_forall.mp hn
        exact ⟨n,fun v hv => (hB' _).mpr ((Bool.not_eq_true _).mp (fun h => hh ⟨v,hv,h⟩))⟩
    exact ⟨hy,hd⟩

#print axioms signed_compact_tree
end InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope

-- exact source: IUCompactConflictSignedCompactDigitsStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope
open Set Function TopologicalSpace MeasureTheory
open InvariantsUniversality.HKLColoring (analytic_inter)
open scoped Classical

/-- Analytic signs for literal natural digits of a good compact
envelope. The graph signs are defined jointly on every raw input
parameter, even when a particular fiber has no compact envelope. -/
theorem signed_compact_envelope_digits (A N : Set (Baire×Baire))
    (hA : AnalyticSet A) (hN : AnalyticSet N) :
    ∃ Yes No : Set (Baire×Baire), AnalyticSet Yes ∧ AnalyticSet No ∧
      ∀ (p : Baire) (K : Set Baire), IsCompact K → (∀ z, (p,z)∈A → z∈K) →
      (∀ z, (p,z)∈N → z∉K) →
      ∃ u : Baire, GoodCompactTree (readTree u) ∧
        (∀ z, (p,z)∈A → z∈branches (readTree u)) ∧
        (∀ z, (p,z)∈N → z∉branches (readTree u)) ∧
        ∀ x : Baire, ((p,x)∈Yes ↔ u (x 0)=x 1) ∧ ((p,x)∈No ↔ u (x 0)≠x 1) := by
  obtain ⟨Y,D,hY,hD,hT⟩ := signed_compact_tree A N hA hN
  let Yes : Set (Baire×Baire) := {x |
    x.1∈Y (wordAt (x.2 0)) ∧ x.2 1=1 ∨ x.1∈D (wordAt (x.2 0)) ∧ x.2 1=0}
  let No : Set (Baire×Baire) := {x |
    x.1∈Y (wordAt (x.2 0)) ∧ x.2 1≠1 ∨ x.1∈D (wordAt (x.2 0)) ∧ x.2 1≠0}
  have hm (G : List ℕ→Set Baire) (hG : ∀ w, AnalyticSet (G w)) :
      AnalyticSet {x : Baire×Baire | x.1∈G (wordAt (x.2 0))} := by
    rw [show {x : Baire×Baire | x.1∈G (wordAt (x.2 0))} =
      ⋃ n : ℕ, {x | x.2 0=n} ∩ {x | x.1∈G (wordAt n)} by
        ext x
        simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
        exact ⟨fun h=>⟨_,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩]
    exact AnalyticSet.iUnion fun n => analytic_inter
      ((measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_snd) measurable_const).analyticSet)
      ((hG (wordAt n)).preimage continuous_fst)
  have hb (n : ℕ) : MeasurableSet {x : Baire×Baire | x.2 1=n} :=
    measurableSet_eq_fun ((measurable_pi_apply 1).comp measurable_snd) measurable_const
  have hYes : AnalyticSet Yes := analytic_union_exact
    (analytic_inter (hm Y hY) (hb 1).analyticSet) (analytic_inter (hm D hD) (hb 0).analyticSet)
  have hNo : AnalyticSet No := analytic_union_exact
    (analytic_inter (hm Y hY) (hb 1).compl.analyticSet) (analytic_inter (hm D hD) (hb 0).compl.analyticSet)
  refine ⟨Yes,No,hYes,hNo,fun p K hK hp hNK => ?_⟩
  obtain ⟨T,hGood,hAp,hNp,hSigns⟩ := hT p K hK hp hNK
  let u : Baire := fun n => if T (wordAt n) then 1 else 0
  have hRead : readTree u=T := by
    funext w
    cases h : T w <;> simp [readTree,u,wordAt,h]
  refine ⟨u,hRead.symm ▸ hGood,fun z hz => hRead.symm ▸ hAp z hz,fun z hz => hRead.symm ▸ hNp z hz,?_⟩
  intro x
  have hpos := (hSigns (wordAt (x 0))).1
  have hneg := (hSigns (wordAt (x 0))).2
  cases h : T (wordAt (x 0)) <;>
    simp [Yes,No,u,hpos,hneg,h] <;> exact ⟨eq_comm,not_congr eq_comm⟩

#print axioms signed_compact_envelope_digits
end InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope

-- exact source: IUCompactConflictNumberedAnalyticSliceStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope
open Set Function TopologicalSpace MeasureTheory
open scoped Classical

/-- One fixed numbered bank of analytic slices of an analytic family.
Every nonempty fiber covered by closed sets has a nonempty member of
this same bank lying in one actual original closed set. The fiberwise
closed source is obtained by retaining the first coordinate of a
single continuous presentation. -/
theorem analytic_numbered_slice_in_closed_piece {R : Set (Baire×Baire)} (hR : AnalyticSet R) :
    ∃ A : ℕ→Set (Baire×Baire), (∀ i, AnalyticSet (A i) ∧ A i ⊆ R) ∧
      ∀ p (K : ℕ→Set Baire), (∀ n, IsClosed (K n)) →
        (∀ y, (p,y)∈R → y∈⋃ n, K n) → (∃ y, (p,y)∈R) →
        ∃ i n, (∃ y, (p,y)∈A i) ∧ ∀ y, (p,y)∈A i → y∈K n := by
  rw [AnalyticSet] at hR
  rcases hR with rfl | ⟨e,he,hEq⟩
  · exact ⟨fun _ => ∅,fun _ => ⟨analyticSet_empty,subset_rfl⟩,by simp⟩
  let A (i : ℕ) := e '' {z | realizes (wordAt i) z}
  have hA (i : ℕ) : AnalyticSet (A i) ∧ A i⊆R :=
    ⟨(realizes_fixed_word_borel _).analyticSet.image_of_continuous he,
      image_subset_range _ _ |>.trans hEq.le⟩
  refine ⟨A,hA,fun p K hK hCover hNon => ?_⟩
  let C := {x | (e x).1=p}
  have hC : IsClosed C := isClosed_eq he.fst continuous_const
  have hN : C.Nonempty := by
    obtain ⟨y,hy⟩ := hNon
    rw [←hEq] at hy
    obtain ⟨z,hz⟩ := hy
    exact ⟨z,congrArg Prod.fst hz⟩
  have hCov : (Prod.snd ∘ e) '' C ⊆ ⋃ n, K n := by
    rintro _ ⟨z,hz,rfl⟩
    change (e z).1=p at hz
    apply hCover
    rw [← hz,Function.comp_apply,Prod.eta,← hEq]
    exact mem_range_self _
  obtain ⟨z,n,k,hz,hlocal⟩ := closed_image_local_in_one hC hN he.snd K hK hCov
  let i := Encodable.encode (prefixOf z k)
  have hw : wordAt i=prefixOf z k := by simp [wordAt,i]
  refine ⟨i,n,⟨(e z).2,⟨z,?_,?_⟩⟩,?_⟩
  · rw [hw]
    exact (realizes_prefix z z k).mpr (fun _ _ => rfl)
  · change (e z).1=p at hz
    exact Prod.ext hz rfl
  · rintro y ⟨w,hm,heq⟩
    rw [hw] at hm
    refine hlocal ⟨w,⟨congrArg Prod.fst heq,
      PiNat.mem_cylinder_iff.mpr ((realizes_prefix z w k).mp hm)⟩,congrArg Prod.snd heq⟩

#print axioms analytic_numbered_slice_in_closed_piece
end InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope

-- exact source: IUCompactConflictLocalCompiledSlicesStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope
open Set Function TopologicalSpace MeasureTheory OracleArithmetic PairedSeparator
open scoped Classical

/-- The exact analytic families sufficient for local compact coverage
are determined before the auxiliary catalog is chosen. They describe
compact envelopes of the actual residual's numbered analytic slices.
A successful signed program pair is interpreted by the very same
digit-reader bank used to define that residual. -/
theorem local_compact_cover_by_compiled_slices
    (positive negative : Set (Baire×Baire)) (hpos : AnalyticSet positive)
    (hneg : AnalyticSet negative) :
    ∃ Y N : ℕ→Set (Baire×Baire), (∀ i, AnalyticSet (Y i)) ∧ (∀ i, AnalyticSet (N i)) ∧
      ∀ p : Baire,
        (∀ y, (p,y)∈negative ↔ (p,y)∉positive) →
        (∃ K : ℕ→Compacts Baire, ∀ y, (p,y)∈positive ↔ y∈⋃ n, (K n : Set Baire)) →
        (∀ i, ∃ a b : Expr, ∀ z : Baire,
          (exprAccepts (interleave p z) a 0 ↔ (p,z)∈Y i) ∧
          (exprAccepts (interleave p z) b 0 ↔ (p,z)∈N i)) →
        ∀ y, (p,y)∈positive → ∃ i,
          (p,y)∈LocalCompactContains sepDecode digitBasic (arithmeticSignedBank i) negative := by
  let R : Set (Baire×Baire) := {x ∈ positive | ∀ i,
    x∉LocalCompactContains sepDecode digitBasic (arithmeticSignedBank i) negative}
  have hR : AnalyticSet R := outside_localCompact_bank_analytic sepDecode digitBasic
    negative digitBasic_borel hneg arithmeticSignedBank arithmeticSignedBank_borel positive hpos
  obtain ⟨A,hA,hSlice⟩ := analytic_numbered_slice_in_closed_piece hR
  choose Y N hY hN hDigit using fun i => signed_compact_envelope_digits (A i) negative (hA i).1 hneg
  refine ⟨Y,N,hY,hN,fun p hSigns hCompact hCodes y hy => ?_⟩
  by_contra hn
  have hry : (p,y)∈R := ⟨hy,by simpa only [not_exists] using hn⟩
  obtain ⟨K,hK⟩ := hCompact
  obtain ⟨i,n,⟨z,hz⟩,hK'⟩ := hSlice p (fun n => (K n : Set Baire))
    (fun n => (K n).isCompact.isClosed) (fun w h => (hK w).mp h.1) ⟨y,hry⟩
  obtain ⟨u,hGood,hIn,hOut,hRead⟩ := hDigit i p (K n) (K n).isCompact hK'
    (fun w hm h => (hSigns w).mp hm ((hK w).mpr (mem_iUnion.mpr ⟨n,h⟩)))
  obtain ⟨a,b,hAB⟩ := hCodes i
  have hComp : {s | exprAccepts (interleave p s) b 0}=
      {s | exprAccepts (interleave p s) a 0}ᶜ := by
    ext s
    simp only [mem_ofPred_eq,mem_compl_iff,(hAB s).1,(hAB s).2,(hRead s).1,(hRead s).2]
  obtain ⟨j,hj⟩ := arithmeticSignedDigitBank_exact a b
  obtain ⟨hjValid,hjGraph⟩ := hj p u hComp (fun k d =>
    (hAB (digitPoint (k,d))).1.trans (by simpa [digitPoint] using (hRead (digitPoint (k,d))).1))
  have hReadGood : (p,u)∉CompactReject negative := by
    rintro (hn | ⟨w,hw,hn⟩)
    · exact hn hGood
    · exact hOut w hn hw
  exact ((hA i).2 hz).2 j ⟨hjValid,u,hjGraph,hReadGood,hIn z hz⟩

#print axioms local_compact_cover_by_compiled_slices
end InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope

-- exact source: IUCompactConflictSafeCompactDomainsStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope
open Set Function TopologicalSpace MeasureTheory TreeRankReader
open scoped Classical

variable {A : Type u} [Countable A]
  (tag : ℕ→A ⊕ Bool) (basic : A→Set (ℕ×ℕ)) (hBasic : ∀ a, MeasurableSet (basic a))
  (bank : ℕ→Baire→NatSyntax) (hBank : ∀ i, Measurable (bank i))
  (positive negative : Set (Baire×Baire)) (hPos : AnalyticSet positive) (hNeg : AnalyticSet negative)

include hBasic hBank hPos hNeg in
/-- The local indexed covers can be made safe on every point of any
covered fiber. The analytic supports are selected using legal readers;
a signed separator can enlarge a support only within legal points. -/
theorem signed_safe_compact_cover_domains :
    ∃ Y N : ℕ→Set Baire, (∀ i, AnalyticSet (Y i)) ∧ (∀ i, AnalyticSet (N i)) ∧
      ∀ x : Baire, (∀ y, (x,y)∈positive →
        ∃ i, (x,y)∈LocalCompactContains tag basic (bank i) negative) →
      (∀ i, (x∈Y i ↔ x∉N i) ∧ (x∈Y i → x∈LocallyValidCompactRead tag basic (bank i) negative)) ∧
      (∀ y, (x,y)∈positive → ∃ i, x∈Y i ∧ (x,y)∈LocalCompactContains tag basic (bank i) negative) := by
  let R : ℕ→Set (Baire×Baire)
    | 0 => positiveᶜ
    | i+1 => LocalCompactContains tag basic (bank i) negative
  have hR : ∀ i, AnalyticSet (R i)ᶜ := by
    rintro (_ | i)
    · simpa [R] using hPos
    · exact localCompactNotContains_analytic tag basic _ negative hBasic (hBank i) hNeg
  obtain ⟨C,_,hC,_,hChoice⟩ := coanalytic_number_choice_signed_coded
    writeBairePair readBairePair writeBairePair_continuous.measurable
    readBairePair_continuous.measurable read_writeBairePair R hR
  let S (i : ℕ) := Prod.fst '' C (i+1)
  let B (i : ℕ) := (LocallyValidCompactRead tag basic (bank i) negative)ᶜ
  have hS (i : ℕ) : AnalyticSet (S i) := (hC (i+1)).image_of_continuous continuous_fst
  have hB (i : ℕ) : AnalyticSet (B i) :=
    locallyInvalidCompactRead_analytic tag basic _ negative hBasic (hBank i) hNeg
  choose Y N hY hN hYN using fun i => analytic_binary_choice_separator
    (id : Baire→Baire) id measurable_id measurable_id (fun _ => rfl) (S i) (B i) (hS i) (hB i)
  refine ⟨Y,N,hY,hN,fun x hx => ?_⟩
  have total (y : Baire) : ∃ i, (x,y)∈R i := by
    by_cases h : (x,y)∈positive
    · obtain ⟨i,hi⟩ := hx y h
      exact ⟨i+1,hi⟩
    · exact ⟨0,h⟩
  have safe (i : ℕ) : ¬ (x∈S i ∧ x∈B i) := by
    rintro ⟨⟨⟨x',y⟩,hC',hx'⟩,hb⟩
    change x'=x at hx'
    subst x'
    obtain ⟨j,hj,hjS⟩ := hChoice (x,y) (total y)
    have he : i+1=j := (hjS _).1.mp hC'
    rw [←he] at hj
    obtain ⟨hValid,z,hGraph,hReject,_⟩ := hj
    exact hb ⟨hValid,z,hGraph,hReject⟩
  refine ⟨fun i => ⟨(hYN i x (safe i)).1,?_⟩,?_⟩
  · intro hy
    by_contra hn
    exact (hYN i x (safe i)).1.mp hy ((hYN i x (safe i)).2.2 hn)
  · intro y hy
    obtain ⟨(_ | i),hi,hiS⟩ := hChoice (x,y) (total y)
    · exact False.elim (hi hy)
    · exact ⟨i,(hYN i x (safe i)).2.1 ⟨(x,y),(hiS _).1.mpr rfl,rfl⟩,hi⟩

#print axioms signed_safe_compact_cover_domains
end InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope

-- exact source: IUCompactConflictSafeCompactColumnDigitsStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope
open Set Function TopologicalSpace MeasureTheory
open InvariantsUniversality.HKLColoring (analytic_inter)
open scoped Classical

variable {A : Type u} [Countable A]
  (tag : ℕ→A ⊕ Bool) (basic : A→Set (ℕ×ℕ)) (hBasic : ∀ a, MeasurableSet (basic a))
  (bank : ℕ→Baire→NatSyntax) (hBank : ∀ i, Measurable (bank i))
  (positive negative : Set (Baire×Baire)) (hPos : AnalyticSet positive) (hNeg : AnalyticSet negative)

include hBasic hBank hPos hNeg in
/-- After local coverage, these are genuine global analytic digit
formulae for countably many uniformly legal compact columns. A
column is the exact chosen reader on its safe domain and the empty
tree elsewhere. Formulae remain analytic outside covered fibers. -/
theorem safely_padded_column_digit_signs :
    ∃ P N : ℕ→Set (Baire×Baire), (∀ i, AnalyticSet (P i)) ∧ (∀ i, AnalyticSet (N i)) ∧
      ∀ x : Baire, (∀ y, (x,y)∈positive →
        ∃ i, (x,y)∈LocalCompactContains tag basic (bank i) negative) →
      ∃ t : ℕ→Baire,
        (∀ i, GoodCompactTree (readTree (t i)) ∧
          (∀ y, (x,y)∈negative → y∉branches (readTree (t i))) ∧
          ∀ z : Baire,
            ((x,z)∈P i ↔ t i (z 0)=z 1) ∧ ((x,z)∈N i ↔ t i (z 0)≠z 1)) ∧
        ∀ y, (x,y)∈positive → ∃ i, y∈branches (readTree (t i)) := by
  obtain ⟨Y,D,hY,hD,hDomain⟩ := signed_safe_compact_cover_domains tag basic hBasic
    bank hBank positive negative hPos hNeg
  let read (i : ℕ) (z : Baire×Baire) : NatSyntax×(ℕ×ℕ) :=
    (bank i z.1,z.2 0,z.2 1)
  let P (i : ℕ) : Set (Baire×Baire) :=
    {z | z.1∈Y i ∧ read i z ∈ ReadSign tag basic true ∨ z.1∈D i ∧ z.2 1=0}
  let N (i : ℕ) : Set (Baire×Baire) :=
    {z | z.1∈Y i ∧ read i z ∈ ReadSign tag basic false ∨ z.1∈D i ∧ z.2 1≠0}
  have hRead (i : ℕ) : Measurable (read i) :=
    ((hBank i).comp measurable_fst).prodMk
      (((measurable_pi_apply 0).comp measurable_snd).prodMk
        ((measurable_pi_apply 1).comp measurable_snd))
  have h0 : MeasurableSet {z : Baire×Baire | z.2 1=0} :=
    measurableSet_eq_fun ((measurable_pi_apply 1).comp measurable_snd) measurable_const
  have hP (i : ℕ) : AnalyticSet (P i) := analytic_union_exact
    (analytic_inter ((hY i).preimage continuous_fst)
      (analytic_measurable_preimage (hRead i) (truthSign_analytic tag basic hBasic true)))
    (analytic_inter ((hD i).preimage continuous_fst) h0.analyticSet)
  have hN (i : ℕ) : AnalyticSet (N i) := analytic_union_exact
    (analytic_inter ((hY i).preimage continuous_fst)
      (analytic_measurable_preimage (hRead i) (truthSign_analytic tag basic hBasic false)))
    (analytic_inter ((hD i).preimage continuous_fst) h0.compl.analyticSet)
  refine ⟨P,N,hP,hN,fun x hx => ?_⟩
  obtain ⟨hDom,hCov⟩ := hDomain x hx
  have hColumn (i : ℕ) (hi : x∈Y i) : ∃ z : Baire,
      (bank i x,z)∈ReadGraph tag basic ∧ (x,z)∉CompactReject negative :=
    (hDom i).2 hi |>.2
  let t (i : ℕ) : Baire := if h : x∈Y i then (hColumn i h).choose else fun _=>0
  have ht (i : ℕ) (h : x∈Y i) :
      (bank i x,t i)∈ReadGraph tag basic ∧ (x,t i)∉CompactReject negative := by
    simpa only [t,dite_eq_left h] using (hColumn i h).choose_spec
  refine ⟨t,?_ ,?_⟩
  · intro i
    by_cases h : x∈Y i
    · have hNot : bank i x∉InvalidDigitReader tag basic := ((hDom i).2 h).1
      have hValid : rawValid (interpretTags tag (bank i x)) := by
        by_contra hBad
        exact hNot (Or.inl hBad)
      have hPosRead (k d : ℕ) :
          (bank i x,k,d)∈ReadSign tag basic true ↔ t i k=d := by
        constructor
        · intro hd
          by_contra! hn
          exact hNot (Or.inr (Or.inl ⟨k,t i k,d,hn,(ht i h).1 k,hd⟩))
        · rintro rfl
          exact (ht i h).1 k
      have hNegRead (k d : ℕ) :
          (bank i x,k,d)∈ReadSign tag basic false ↔ t i k≠d :=
        (truthNegative_iff basic hValid (k,d)).trans
          (not_congr ((truthPositive_iff basic hValid (k,d)).symm.trans (hPosRead k d)))
      have hNC : x∉D i := (hDom i).1.mp h
      have hGood : GoodCompactTree (readTree (t i)) := by
        by_contra hb
        exact (ht i h).2 (Or.inl hb)
      have hNoPoint (y) (hy : (x,y)∈negative) (hb : y∈branches (readTree (t i))) : False :=
        (ht i h).2 (Or.inr ⟨y,hb,hy⟩)
      refine ⟨hGood,hNoPoint,fun z => ?_⟩
      simpa only [P,N,mem_ofPred_eq,h,hNC,true_and,false_and,or_false,read] using
        And.intro (hPosRead (z 0) (z 1)) (hNegRead (z 0) (z 1))
    · have hNC : x∈D i := not_not.mp ((hDom i).1.not.mp h)
      have hTe : t i = fun _=>0 := by simp only [t,dite_eq_right h]
      have he : readTree (t i) = fun _=>false := by
        funext w
        simp [hTe,readTree]
      have hG : GoodCompactTree (readTree (t i)) := by
        rw [he]
        refine ⟨?_,?_,?_⟩
        · intro w v hBad
          cases hBad
        · intro w
          have hEmpty : {i : ℕ | (fun _ : List ℕ => false) (w++[i])=true} = ∅ := by simp
          exact hEmpty.symm ▸ finite_empty
        · intro w hBad
          cases hBad
      refine ⟨hG,fun y _ hy => ?_,fun z => ?_⟩
      · have hy0 := hy 0
        rw [he] at hy0
        cases hy0
      · simp only [P,N,mem_ofPred_eq,h,hNC,false_and,true_and,false_or,hTe]
        exact ⟨eq_comm,not_congr eq_comm⟩
  · intro y hy
    obtain ⟨i,hi,hReader,z,hz,_,hIn⟩ := hCov y hy
    obtain ⟨_,_,hUni⟩ := validDigitReader_unique tag basic (bank i x) hReader
    have he : z=t i := (hUni z hz).trans (hUni (t i) (ht i hi).1).symm
    exact ⟨i,he ▸ hIn⟩

#print axioms safely_padded_column_digit_signs
end InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope

-- exact source: IUCompactConflictCompactCoverageStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory TopologicalSpace
open InvariantsUniversality.HKLColoring (analytic_inter)
open scoped Classical

theorem goodTree_branch_nonempty_iff {A : TreeCode} (hA : GoodCompactTree A) :
    (branches A).Nonempty ↔ A []=true := by
  constructor
  · exact fun ⟨_,hx⟩ => hx 0
  · intro hRoot
    apply (branch_iff_nodes_all_levels hA.1 hA.2.1).mpr
    intro n
    induction n with
    | zero => exact ⟨[],rfl,hRoot⟩
    | succ n ih =>
      obtain ⟨p,hl,hT⟩ := ih
      obtain ⟨j,hj⟩ := hA.2.2 p hT
      exact ⟨p++[j],by simp [hl],hj⟩

section
variable {A : Type u} {P : Type v} {X : Type w}
    (tag : ℕ → A ⊕ Bool) (basic : A → Set (ℕ × ℕ))
    (bank : ℕ → (P × X) → NatSyntax) (negative : Set ((P × X) × Baire))

def AcceptedColumnAt {Z : Type r} (location : Z → P × X) (reject : Set (Z × Baire))
    (p : Z) : Prop :=
  ∃ n, (location p).1 ∈ ValidCompactColumn tag basic (bank n) negative ∧
    bank n (location p) ∉ InvalidDigitReader tag basic ∧
    ∃ z, (bank n (location p),z) ∈ ReadGraph tag basic ∧ (p,z) ∉ reject

def NonemptyRootReject : Set ((P × X) × Baire) :=
  {p | readTree p.2 [] ≠ true}

def ContainsPointReject : Set (((P × X) × Baire) × Baire) :=
  {p | p.1.2 ∉ branches (readTree p.2)}

def GoodCoveredField (positive : Set ((P × X) × Baire)) : Set P :=
  {p | (∀ x : X, AcceptedColumnAt tag basic bank negative id NonemptyRootReject (p,x)) ∧
    ∀ x : X, ∀ y : Baire, ((p,x),y) ∈ positive →
      AcceptedColumnAt tag basic bank negative Prod.fst ContainsPointReject ((p,x),y)}

variable [Countable A]
  [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  (hm : ∀ a, MeasurableSet (basic a)) (hbank : ∀ n, Measurable (bank n))
  (hn : AnalyticSet negative)

include hm hbank hn in
theorem noAcceptedColumnAt_analytic {Z : Type r}
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (location : Z → P × X) (hL : Measurable location) (reject : Set (Z × Baire))
    (hr : AnalyticSet reject) :
    AnalyticSet {p | ¬ AcceptedColumnAt tag basic bank negative location reject p} := by
  let R (n : ℕ) : Set Z :=
    ((Prod.fst ∘ location) ⁻¹' (ValidCompactColumn tag basic (bank n) negative)ᶜ) ∪
    {p | ¬ ((bank n (location p) ∉ InvalidDigitReader tag basic) ∧
      ∃ z, (bank n (location p),z) ∈ ReadGraph tag basic ∧ (p,z) ∉ reject)}
  have hR (n : ℕ) : AnalyticSet (R n) := by
    apply analytic_union_exact
    · exact analytic_measurable_preimage (measurable_fst.comp hL)
        (invalidCompactColumn_analytic tag basic (bank n) negative hm (hbank n) hn)
    · have h := parameter_restricted_digit_quantification tag basic hm
        (fun _ => bank n ∘ location) (fun _ => (hbank n).comp hL) reject hr
      convert h using 1
      ext p
      simp
  convert AnalyticSet.iInter hR using 1
  ext p
  simp [AcceptedColumnAt,R]
  exact forall_congr' fun _ => imp_iff_not_or

include hm hbank hn in
/-- Both field checks have coanalytic complexity with this actual indexed
reader bank: every section is nonempty and all of its points are covered.
No quantification over arbitrary lists of externally supplied compacta. -/
theorem notGoodCoveredField_analytic (positive : Set ((P × X) × Baire)) (hpos : AnalyticSet positive) :
    AnalyticSet ((GoodCoveredField tag basic bank negative positive)ᶜ) := by
  have hr : AnalyticSet (NonemptyRootReject (P:=P) (X:=X)) := by
    change AnalyticSet ((fun p : (P × X) × Baire => readTree p.2 []) ⁻¹' ({true}:Set Bool)ᶜ)
    exact (((continuous_apply ([]:List ℕ)).comp (readTree_continuous.comp continuous_snd)).measurable
      (measurableSet_singleton true).compl).analyticSet
  have hb : AnalyticSet (ContainsPointReject (P:=P) (X:=X)) :=
    ((branch_joint_closed.preimage ((readTree_continuous.comp continuous_snd).prodMk
      continuous_fst.snd)).isOpen_compl.measurableSet).analyticSet
  have h1 := noAcceptedColumnAt_analytic tag basic bank negative hm hbank hn id measurable_id
    NonemptyRootReject hr |>.image_of_continuous (continuous_fst : Continuous (Prod.fst : P × X → P))
  have h2 := noAcceptedColumnAt_analytic tag basic bank negative hm hbank hn Prod.fst measurable_fst
    ContainsPointReject hb
  convert analytic_union_exact h1 ((analytic_inter hpos h2).image_of_continuous
    (continuous_fst.fst : Continuous (fun z : (P×X) × Baire => z.1.1))) using 1
  ext p
  simp [GoodCoveredField,not_forall]
  rw [imp_iff_not_or,not_forall]

end

section
variable {A : Type u} {P : Type v} {X : Type w}
    (tag : ℕ → A ⊕ Bool) (basic : A → Set (ℕ × ℕ))
    (bank : ℕ → (P × X) → NatSyntax)
    (negative positive : Set ((P × X) × Baire)) (p : P)
    (hsigns : ∀ x y, ((p,x),y) ∈ negative ↔ ((p,x),y) ∉ positive)

include hsigns in
/-- Semantic soundness of the bank test: true nonempty Kσ sections on every
input, and a literal columnwise witness of coverage. This is one-way
without the effective decomposition theorem supplying complete banks. -/
theorem goodCoveredField_sound (hp : p ∈ GoodCoveredField tag basic bank negative positive) :
    ∀ x, ({y | ((p,x),y) ∈ positive} : Set Baire).Nonempty ∧
      ∃ K : ℕ → Compacts Baire, {y | ((p,x),y) ∈ positive} = ⋃ n, (K n : Set Baire) := by
  classical
  intro x
  have hGood := (show _ ∧ _ from hp)
  let V := fun n => p ∈ ValidCompactColumn tag basic (bank n) negative
  have hValid (n : ℕ) (h : V n) :=
    (validCompactColumn_exact tag basic (bank n) negative p).mp h x
  let T (n : ℕ) (h : V n) : TreeCode := Classical.choose (hValid n h).2.1.exists
  have hT (n : ℕ) (h : V n) : (p,x,T n h) ∈ CompactColumnGraph tag basic (bank n) :=
    Classical.choose_spec (hValid n h).2.1.exists
  have hGoodT (n : ℕ) (h : V n) := (hValid n h).2.2 _ (hT n h)
  let K (n : ℕ) : Compacts Baire :=
    if h : V n then ⟨branches (T n h),branches_compact (hGoodT n h).1.1 (hGoodT n h).1.2.1⟩
    else ⟨∅,isCompact_empty⟩
  have hk (n : ℕ) (h : V n) : (K n : Set Baire) = branches (T n h) := by
    unfold K; rw [dite_eq_left h]; rfl
  have hEmpty (n : ℕ) (h : ¬ V n) : (K n : Set Baire) = ∅ := by
    unfold K; rw [dite_eq_right h]; rfl
  have same (n : ℕ) (h : V n) (z : Baire) (hz : (bank n (p,x),z) ∈ ReadGraph tag basic) :
      readTree z = T n h := by
    obtain ⟨t,ht,hu⟩ := (hValid n h).2.1
    exact (hu _ ⟨z,hz,rfl⟩).trans (hu _ (hT n h)).symm
  refine ⟨?_,K,?_⟩
  · obtain ⟨n,h,nv,z,hz,hR⟩ := hGood.1 x
    have ht : readTree z []=true := not_not.mp hR
    have hT0 : T n h []=true := same n h z hz ▸ ht
    obtain ⟨y,hy⟩ := goodTree_branch_nonempty_iff (hGoodT n h).1 |>.mpr hT0
    exact ⟨y,not_not.mp ((hsigns x y).not.mp ((hGoodT n h).2 y hy))⟩
  · ext y
    constructor
    · intro hy
      obtain ⟨n,h,hv,z,hz,hReject⟩ := hGood.2 x y hy
      have hBranch : y ∈ branches (readTree z) := not_not.mp hReject
      refine mem_iUnion.mpr ⟨n,?_⟩
      rw [hk n h]
      exact same n h z hz ▸ hBranch
    · intro hy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      by_cases h : V n
      · have hB : y ∈ branches (T n h) := hk n h ▸ hn
        exact not_not.mp ((hsigns x y).not.mp ((hGoodT n h).2 y hB))
      · exfalso
        exact (hEmpty n h ▸ hn : y ∈ (∅ : Set Baire))

/-- Converse limited to the explicit exhaustive bank premise. In particular
nothing here manufactures a compact catalogue from Kσ sections. -/
theorem goodCoveredField_from_positive_coverage
    (hNonempty : ∀ x : X, ({y | ((p,x),y) ∈ positive} : Set Baire).Nonempty)
    (hCover : ∀ x : X, ∀ y : Baire, ((p,x),y) ∈ positive →
      AcceptedColumnAt tag basic bank negative Prod.fst ContainsPointReject ((p,x),y)) :
    p ∈ GoodCoveredField tag basic bank negative positive := by
  refine ⟨fun x => ?_,hCover⟩
  obtain ⟨y,hy⟩ := hNonempty x
  obtain ⟨n,hn,hValid,z,hz,hBranch⟩ := hCover x y hy
  have hB : y ∈ branches (readTree z) := not_not.mp hBranch
  refine ⟨n,hn,hValid,z,hz,?_⟩
  change ¬ (readTree z [] ≠ true)
  exact not_not.mpr (hB 0)

end

#print axioms notGoodCoveredField_analytic
#print axioms goodCoveredField_sound
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictFullCompactBankStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope
open Set Function MeasureTheory TopologicalSpace OracleArithmetic PairedSeparator
open scoped Classical

theorem evenTape_continuous : Continuous evenTape :=
  continuous_pi fun _ => continuous_apply _
theorem oddTape_continuous : Continuous oddTape :=
  continuous_pi fun _ => continuous_apply _

theorem interleave_continuous : Continuous (fun p : Baire×Baire => interleave p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases h : i%2=0
  · simpa only [interleave,ite_eq_left h,Function.comp_def] using
      (continuous_apply (i/2)).comp (continuous_fst : Continuous (Prod.fst : Baire×Baire→Baire))
  · simpa only [interleave,ite_eq_right h,Function.comp_def] using
      (continuous_apply (i/2)).comp (continuous_snd : Continuous (Prod.snd : Baire×Baire→Baire))

def locationTape (raw catalog x : Baire) : Baire := interleave (interleave raw catalog) x

def compactCatalogAddress (i : ℕ) : ℕ := 2*(2*(2*i+1))

theorem compactCatalogAddress_primrec : Nat.Primrec compactCatalogAddress :=
  Primrec.nat_iff.mp (Primrec.nat_double.comp
    (Primrec.nat_double.comp Primrec.nat_double_succ))

theorem compactCatalogAddress_exact (p r x z : Baire) :
    interleave (locationTape p r x) z ∘ compactCatalogAddress = r := by
  funext i
  have h₁ := congrFun (evenTape_interleave (locationTape p r x) z) (2*(2*i+1))
  have h₂ := congrFun (evenTape_interleave (interleave p r) x) (2*i+1)
  have h₃ := congrFun (oddTape_interleave p r) i
  exact h₁.trans (h₂.trans h₃)

variable {P : Type u} [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]

/-- Same outer parameter plus one fixed catalog for the entire raw
compact-field code space. Local coverings are obtained by contradiction
from the analytic residual; analytic support separation makes the
readers into uniform total compact columns. The catalog is chosen
before selecting any raw parameter. This is only a boldface argument,
not a claim about effective decomposition in an unaugmented oracle. -/
theorem analytic_field_compact_bank_with_fixed_catalog
    (write : P→Baire) (read : Baire→P) (hWrite : Measurable write) (hRead : Measurable read)
    (hRound : LeftInverse read write)
    (positive negative : Set ((P×Baire)×Baire)) (hPos : AnalyticSet positive)
    (hNeg : AnalyticSet negative) :
    ∃ bank : ℕ→(P×Baire)→NatSyntax, (∀ n, Measurable (bank n)) ∧
      ∀ p : P, (∀ x y, ((p,x),y)∈negative ↔ ((p,x),y)∉positive) →
        (∀ x, ({y | ((p,x),y)∈positive}:Set Baire).Nonempty ∧
          ∃ K : ℕ→Compacts Baire, {y | ((p,x),y)∈positive} = ⋃ n, (K n : Set Baire)) →
        p ∈ GoodCoveredField sepDecode digitBasic bank negative positive := by
  let physical (q : Baire×Baire) : (P×Baire)×Baire :=
    ((read (evenTape (evenTape q.1)),oddTape q.1),q.2)
  have hPhysical : Measurable physical :=
    ((hRead.comp (evenTape_continuous.measurable.comp
      (evenTape_continuous.measurable.comp measurable_fst))).prodMk
        (oddTape_continuous.measurable.comp measurable_fst)).prodMk measurable_snd
  let Pos := physical ⁻¹' positive
  let Neg := physical ⁻¹' negative
  have hP : AnalyticSet Pos := analytic_measurable_preimage hPhysical hPos
  have hN : AnalyticSet Neg := analytic_measurable_preimage hPhysical hNeg
  obtain ⟨Y,N,hY,hN',hLocal⟩ := local_compact_cover_by_compiled_slices Pos Neg hP hN
  obtain ⟨V,W,hV,hW,hGlobal⟩ := safely_padded_column_digit_signs sepDecode digitBasic digitBasic_borel
    arithmeticSignedBank arithmeticSignedBank_borel Pos Neg hP hN
  let readArg (q : Baire) : Baire×Baire := (evenTape q,oddTape q)
  have hArg : Continuous readArg := evenTape_continuous.prodMk oddTape_continuous
  let S (j : ℕ) : Set (Baire×Baire) :=
    let i := Nat.unpair j
    match i.1 with
    | 0 => Y i.2
    | 1 => N i.2
    | 2 => V i.2
    | _+3 => W i.2
  have hS (j : ℕ) : AnalyticSet (S j) := by
    unfold S
    rcases Nat.unpair j with ⟨(_ | _ | _ | k),n⟩
    · exact hY n
    · exact hN' n
    · exact hV n
    · exact hW n
  obtain ⟨r,hCodes⟩ := analytic_family_with_routed_zero_catalog
    (fun i => readArg ⁻¹' S i) (fun i => (hS i).preimage hArg)
  let loc (p : P) (x : Baire) := locationTape (write p) r x
  let bank (n : ℕ) (q : P×Baire) := arithmeticSignedBank n (loc q.1 q.2)
  have hLoc : Measurable (fun q : P×Baire => loc q.1 q.2) :=
    interleave_continuous.measurable.comp
      ((interleave_continuous.measurable.comp ((hWrite.comp measurable_fst).prodMk measurable_const)).prodMk
         measurable_snd)
  refine ⟨bank,fun n => (arithmeticSignedBank_borel n).comp hLoc,fun p hp hCompact => ?_⟩
  have hData (x y : Baire) : physical (loc p x,y)=((p,x),y) := by
    simp [loc,locationTape,physical,hRound p]
  have route (j : ℕ) : ∃ a : Expr, ∀ x z : Baire,
      exprAccepts (interleave (loc p x) z) a 0 ↔ (loc p x,z)∈S j := by
    obtain ⟨a,ha⟩ := hCodes compactCatalogAddress compactCatalogAddress_primrec j
    refine ⟨a,fun x z => ?_⟩
    simpa only [readArg,mem_preimage,evenTape_interleave,oddTape_interleave] using
      ha (interleave (loc p x) z) (compactCatalogAddress_exact (write p) r x z)
  have hPC (x y : Baire) : (loc p x,y)∈Pos ↔ ((p,x),y)∈positive := by
    simp only [Pos,mem_preimage,hData]
  have hNC (x y : Baire) : (loc p x,y)∈Neg ↔ ((p,x),y)∈negative := by
    simp only [Neg,mem_preimage,hData]
  have hLocalCover (x y) (hy : (loc p x,y)∈Pos) : ∃ i,
      (loc p x,y)∈LocalCompactContains sepDecode digitBasic (arithmeticSignedBank i) Neg := by
    apply hLocal (loc p x) (fun z => (hNC x z).trans ((hp x z).trans (not_congr (hPC x z).symm))) _ _ y hy
    · obtain ⟨K,hK⟩ := (hCompact x).2
      exact ⟨K,fun w => (hPC x w).trans (show w∈{z | ((p,x),z)∈positive} ↔ _ by rw [hK])⟩
    · intro i
      obtain ⟨a,ha⟩ := route (Nat.pair 0 i)
      obtain ⟨b,hb⟩ := route (Nat.pair 1 i)
      exact ⟨a,b,fun z => by simpa only [S,Nat.unpair_pair] using And.intro (ha x z) (hb x z)⟩
  choose t hT hTCov using fun x => hGlobal (loc p x) (hLocalCover x)
  apply goodCoveredField_from_positive_coverage sepDecode digitBasic bank negative positive p
    (fun x => (hCompact x).1)
  intro x y hy
  obtain ⟨i,hi⟩ := hTCov x y ((hPC x y).mpr hy)
  obtain ⟨a,ha⟩ := route (Nat.pair 2 i)
  obtain ⟨b,hb⟩ := route (Nat.pair 3 i)
  have hSign (x' z : Baire) :
      (exprAccepts (interleave (loc p x') z) a 0 ↔ t x' i (z 0)=z 1) ∧
      (exprAccepts (interleave (loc p x') z) b 0 ↔ t x' i (z 0)≠z 1) := by
    have h1 : exprAccepts (interleave (loc p x') z) a 0 ↔ (loc p x',z)∈V i := by
      simpa only [S,Nat.unpair_pair] using ha x' z
    have h2 : exprAccepts (interleave (loc p x') z) b 0 ↔ (loc p x',z)∈W i := by
      simpa only [S,Nat.unpair_pair] using hb x' z
    exact ⟨h1.trans ((hT x' i).2.2 z).1,h2.trans ((hT x' i).2.2 z).2⟩
  obtain ⟨j,hj⟩ := arithmeticSignedDigitBank_exact a b
  have hDecode (x' : Baire) : bank j (p,x') ∉ InvalidDigitReader sepDecode digitBasic ∧
      (bank j (p,x'),t x' i)∈ReadGraph sepDecode digitBasic := by
    apply hj (loc p x') (t x' i) _ _
    · ext z
      exact ((hSign x' z).2).trans (not_congr ((hSign x' z).1).symm)
    · intro k d
      simpa [digitPoint] using (hSign x' (digitPoint (k,d))).1
  have hValid : p∈ValidCompactColumn sepDecode digitBasic (bank j) negative := by
    intro x'
    refine ⟨(hDecode x').1,t x' i,(hDecode x').2,?_⟩
    rintro (hBad | ⟨y',hy',hNeg'⟩)
    · exact hBad (hT x' i).1
    · exact (hT x' i).2.1 y' ((hNC x' y').mpr hNeg') hy'
  exact ⟨j,hValid,(hDecode x).1,t x i,(hDecode x).2,not_not.mpr hi⟩

#print axioms analytic_field_compact_bank_with_fixed_catalog
end InvariantsUniversality.CompactIncompatibility.TreeLower.CompactEnvelope

-- exact source: IUCompactConflictPrunedHitStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function
open scoped Classical

def prepend (p : List ℕ) (z : Baire) : Baire :=
  fun i => if h : i<p.length then p[i]'h else z (i-p.length)

theorem prefixOf_prepend_short (p : List ℕ) (z : Baire) {n : ℕ} (hn : n ≤ p.length) :
    prefixOf (prepend p z) n = p.take n := by
  apply List.ext_getElem
  · simp [prefixOf,Nat.min_eq_left hn]
  · intro i hi hi'
    have h : i<p.length := by
      have hh : i<n := by simpa [prefixOf] using hi
      exact hh.trans_le hn
    rw [prefixOf_getElem]
    simp [prepend,h]

theorem prefixOf_prepend (p : List ℕ) (z : Baire) (n : ℕ) :
    prefixOf (prepend p z) (p.length+n) = p ++ prefixOf z n := by
  induction n with
  | zero => simpa [prefixOf] using prefixOf_prepend_short p z le_rfl
  | succ n ih =>
    have hn : prepend p z (p.length+n) = z n := by
      rw [prepend,dite_eq_right (by omega)]
      congr 1
      omega
    calc
      prefixOf (prepend p z) (p.length+(n+1)) =
          prefixOf (prepend p z) (p.length+n) ++ [prepend p z (p.length+n)] :=
        PairedSeparator.prefixOf_succ _ _
      _ = p ++ prefixOf z (n+1) := by rw [ih,hn,PairedSeparator.prefixOf_succ,List.append_assoc]

def wordCylinder (p : List ℕ) : Set Baire := {x | prefixOf x p.length = p}

theorem wordCylinder_clopen (p : List ℕ) : IsClopen (wordCylinder p) :=
  prefixOf_borel_clopen _ {p}

theorem wordCylinder_cylinder (x : Baire) (n : ℕ) :
    wordCylinder (prefixOf x n) = PiNat.cylinder x n := by
  ext y
  rw [PiNat.mem_cylinder_iff]
  change prefixOf y (prefixOf x n).length = prefixOf x n ↔ _
  rw [show (prefixOf x n).length = n by simp [prefixOf]]
  exact ⟨fun h i hi => congrFun (List.ofFn_injective h) ⟨i,hi⟩,
    fun h => congrArg List.ofFn (funext fun i : Fin n => h i i.isLt)⟩

theorem wordCylinder_basis :
    TopologicalSpace.IsTopologicalBasis (range wordCylinder) := by
  have he : range wordCylinder = {S : Set Baire | ∃ (x : Baire) (n : ℕ), S = PiNat.cylinder x n} := by
    ext S
    constructor
    · rintro ⟨p,rfl⟩
      let z : Baire := fun _ => 0
      have h := prefixOf_prepend_short p z (n:=p.length) le_rfl
      refine ⟨prepend p z,p.length,?_⟩
      rw [← wordCylinder_cylinder]
      simp [h]
    · rintro ⟨x,n,rfl⟩
      exact ⟨prefixOf x n,wordCylinder_cylinder x n⟩
  rw [he]
  exact PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)

theorem syntaxPruned_branch_from_root {T : TreeCode} (h : GoodCompactTree T) (hRoot : T []=true) :
    (branches T).Nonempty := by
  apply (branch_iff_nodes_all_levels h.1 h.2.1).mpr
  intro n
  induction n with
  | zero => exact ⟨[],rfl,hRoot⟩
  | succ n ih =>
    obtain ⟨p,hl,hp⟩ := ih
    obtain ⟨i,hi⟩ := h.2.2 p hp
    exact ⟨p++[i],by simp [hl],hi⟩

/-- The syntactic pruning condition is precisely what changes a present
finite node into an actual hit of the compact branch body, with empties
still represented by the wholly empty tree. -/
theorem pruned_hits_cylinder {T : TreeCode} (hT : GoodCompactTree T) (p : List ℕ) :
    (branches T ∩ wordCylinder p).Nonempty ↔ T p=true := by
  constructor
  · rintro ⟨x,hx,hP⟩
    exact hP ▸ hx p.length
  · intro hp
    let S : TreeCode := fun q => T (p++q)
    have hS : GoodCompactTree S := by
      refine ⟨?_,?_,?_⟩
      · intro q r h; exact hT.1 (p++q) r (by simpa only [List.append_assoc] using h)
      · intro q
        simpa only [S,List.append_assoc] using hT.2.1 (p++q)
      · intro q h
        obtain ⟨i,hi⟩ := hT.2.2 (p++q) h
        exact ⟨i,by simpa only [List.append_assoc] using hi⟩
    obtain ⟨z,hz⟩ := syntaxPruned_branch_from_root hS (by simpa [S] using hp)
    have hPre : prefixOf (prepend p z) p.length = p := by
      rw [prefixOf_prepend_short p z le_rfl,List.take_length]
    refine ⟨prepend p z,?_,hPre⟩
    intro n
    by_cases hn : n≤p.length
    · rw [prefixOf_prepend_short p z hn]
      exact prefixClosed_take hT.1 p n hp
    · rw [← Nat.add_sub_of_le (le_of_not_ge hn),prefixOf_prepend]
      exact hz (n-p.length)

theorem wordCylinder_mono_length {x y : Baire} {m n : ℕ} (hn : m≤n)
    (h : prefixOf y n = prefixOf x n) : prefixOf y m = prefixOf x m := by
  have hx := List.ofFn_injective (show List.ofFn (fun i : Fin n => y i.val) =
    List.ofFn (fun i : Fin n => x i.val) from h)
  exact congrArg List.ofFn (funext fun i : Fin m => congrFun hx ⟨i.val,i.isLt.trans_le hn⟩)

#print axioms wordCylinder_basis
#print axioms pruned_hits_cylinder
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictBorelTreeBodyStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory MeasurableSpace TopologicalSpace
open scoped Classical

theorem branches_hits_open {T : TreeCode} (hT : GoodCompactTree T) {U : Set Baire} (hU : IsOpen U) :
    (branches T ∩ U).Nonempty ↔
      ∃ p : List ℕ, wordCylinder p ⊆ U ∧ T p=true := by
  constructor
  · rintro ⟨x,hx,hUx⟩
    obtain ⟨_,⟨p,rfl⟩,hp,hsub⟩ := wordCylinder_basis.exists_subset_of_mem_open hUx hU
    exact ⟨p,hsub,(pruned_hits_cylinder hT p).mp ⟨x,hx,hp⟩⟩
  · rintro ⟨p,hsub,hp⟩
    obtain ⟨x,hx,hp'⟩ := (pruned_hits_cylinder hT p).mpr hp
    exact ⟨x,hx,hsub hp'⟩

theorem branches_subset_open {T : TreeCode} (hT : GoodCompactTree T) {U : Set Baire} (hU : IsOpen U) :
    branches T ⊆ U ↔
      ∃ n : ℕ, ∀ p : List ℕ, p.length=n → T p=true → wordCylinder p ⊆ U := by
  constructor
  · intro h
    let W := {p : List ℕ // wordCylinder p ⊆ U}
    have hCov : branches T ⊆ ⋃ p : W, wordCylinder p.val := by
      intro x hx
      obtain ⟨_,⟨p,rfl⟩,xp,hp⟩ := wordCylinder_basis.exists_subset_of_mem_open (h hx) hU
      exact mem_iUnion.mpr ⟨⟨p,hp⟩,xp⟩
    obtain ⟨F,hF⟩ := (branches_compact hT.1 hT.2.1).elim_finite_subcover
      (fun p : W => wordCylinder p.val) (fun p => (wordCylinder_clopen p.val).isOpen) hCov
    let n := F.sup fun p : W => p.val.length
    refine ⟨n,fun p hp ht y hy => ?_⟩
    obtain ⟨x,hx,hpx⟩ := (pruned_hits_cylinder hT p).mpr ht
    obtain ⟨w,hw⟩ := mem_iUnion.mp (hF hx)
    obtain ⟨hwF,hwx⟩ := mem_iUnion.mp hw
    have hl : w.val.length ≤ n := Finset.le_sup (f:=fun p : W => p.val.length) hwF
    have he : prefixOf y n = prefixOf x n := by
      change prefixOf y p.length = p at hy
      change prefixOf x p.length = p at hpx
      rw [hp] at hy hpx
      exact hy.trans hpx.symm
    have hw' : prefixOf y w.val.length = w.val :=
      (wordCylinder_mono_length hl he).trans hwx
    exact w.property hw'
  · rintro ⟨n,h⟩ x hx
    let p := prefixOf x n
    have hp : p.length=n := by simp [p,prefixOf]
    apply h p hp (hx n)
    change prefixOf x p.length = p
    rw [hp]

abbrev CompactTreeCode := {T : TreeCode // GoodCompactTree T}

def treeBody (T : CompactTreeCode) : Compacts Baire :=
  ⟨branches T.val,branches_compact T.property.1 T.property.2.1⟩

theorem compactTree_bit_borel (p : List ℕ) :
    MeasurableSet {T : CompactTreeCode | T.val p=true} := by
  change MeasurableSet ((fun T : CompactTreeCode => T.val p) ⁻¹' ({true}:Set Bool))
  exact ((measurable_pi_apply p).comp measurable_subtype_coe) (measurableSet_singleton true)

theorem treeBody_hit_preimage_borel {U : Set Baire} (hU : IsOpen U) :
    MeasurableSet {T : CompactTreeCode | ((treeBody T : Set Baire) ∩ U).Nonempty} := by
  rw [show {T : CompactTreeCode | ((treeBody T : Set Baire) ∩ U).Nonempty} =
    ⋃ p : List ℕ, ⋃ (_ : wordCylinder p ⊆ U), {T : CompactTreeCode | T.val p=true} by
    ext T; exact (branches_hits_open T.property hU).trans (by simp)]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ => compactTree_bit_borel p

theorem treeBody_subset_preimage_borel {U : Set Baire} (hU : IsOpen U) :
    MeasurableSet {T : CompactTreeCode | (treeBody T : Set Baire) ⊆ U} := by
  rw [show {T : CompactTreeCode | (treeBody T : Set Baire) ⊆ U} =
    ⋃ n : ℕ, ⋂ p : List ℕ, ⋂ (_ : p.length=n), ⋂ (_ : ¬ wordCylinder p ⊆ U),
      ({T : CompactTreeCode | T.val p=true}ᶜ) by
    ext T
    rw [show T ∈ {T : CompactTreeCode | (treeBody T : Set Baire) ⊆ U} ↔ _ from
      branches_subset_open T.property hU]
    simp only [mem_iUnion,mem_iInter,mem_compl_iff,mem_ofPred_eq]
    exact exists_congr fun _ => forall_congr' fun _ => forall_congr' fun _ => by
      constructor
      · intro h hn hT; exact hn (h hT)
      · intro h hT; by_contra hn; exact h hn hT]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun p =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => (compactTree_bit_borel p).compl

/-- The literal compact branch body of a valid tree is Borel as a
Vietoris compact-valued map, including the empty tree. -/
theorem treeBody_borel :
    @Measurable CompactTreeCode (Compacts Baire) _ (borel _) treeBody := by
  have hB := wordCylinder_basis.compacts
  rw [hB.borel_eq_generateFrom]
  apply measurable_generateFrom
  rintro _ ⟨u,⟨hfin,hu⟩,rfl⟩
  have hU : IsOpen (⋃₀ u) := isOpen_sUnion fun s hs => wordCylinder_basis.isOpen (hu hs)
  have hFin : Countable u := hfin.countable.to_subtype
  have hEq : treeBody ⁻¹' {K : Compacts Baire | (K : Set Baire) ⊆ ⋃₀ u ∧
      ∀ U∈u, ((K : Set Baire) ∩ U).Nonempty} =
        {T : CompactTreeCode | (treeBody T : Set Baire) ⊆ ⋃₀ u} ∩
          ⋂ U : u, {T : CompactTreeCode | ((treeBody T : Set Baire) ∩ U.val).Nonempty} := by
    ext T
    simp
  rw [hEq]
  exact (treeBody_subset_preimage_borel hU).inter
    (MeasurableSet.iInter fun U => treeBody_hit_preimage_borel (wordCylinder_basis.isOpen (hu U.2)))

#print axioms treeBody_borel
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictColumnBorelStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory MeasurableSpace TopologicalSpace
open scoped Classical

theorem fixedParameter_reader_output_borel
    {A : Type u} [Countable A] {X : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (tag : ℕ → A ⊕ Bool) (basic : A → Set (ℕ×ℕ)) (hm : ∀ a, MeasurableSet (basic a))
    (reader : X → NatSyntax) (hr : Measurable reader)
    (y : X → Baire)
    (hValid : ∀ x, reader x ∉ InvalidDigitReader tag basic)
    (hy : ∀ x, (reader x,y x) ∈ ReadGraph tag basic) :
    Measurable y := by
  have hPos (x : X) (k d : ℕ) :
      (reader x,k,d) ∈ ReadSign tag basic true ↔ y x k=d := by
    constructor
    · intro h
      by_contra! hn
      exact hValid x (Or.inr (Or.inl ⟨k,y x k,d,hn,hy x k,h⟩))
    · intro h
      rw [← h]
      exact hy x k
  have hNeg (x : X) (k d : ℕ) :
      (reader x,k,d) ∈ ReadSign tag basic false ↔ y x k≠d := by
    have hv : rawValid (interpretTags tag (reader x)) := by
      by_contra h; exact hValid x (Or.inl h)
    exact (truthNegative_iff basic hv (k,d)).trans
      ((not_congr (truthPositive_iff basic hv (k,d))).symm.trans (not_congr (hPos x k d)))
  refine Measurable.of_eval fun k => measurable_to_countable' fun d => ?_
  let s : Set X := {x | y x k=d}
  have hSa : AnalyticSet s := by
    rw [show s = (fun x => (reader x,k,d)) ⁻¹' ReadSign tag basic true by
      ext x; exact (hPos x k d).symm]
    exact analytic_measurable_preimage (hr.prodMk measurable_const) (truthSign_analytic tag basic hm true)
  have hSc : AnalyticSet sᶜ := by
    rw [show sᶜ = (fun x => (reader x,k,d)) ⁻¹' ReadSign tag basic false by
      ext x; exact (hNeg x k d).symm]
    exact analytic_measurable_preimage (hr.prodMk measurable_const) (truthSign_analytic tag basic hm false)
  exact hSa.measurableSet_of_compl hSc

/-- Once a literal bank entry is valid at one parameter, its compact values
are Borel in x in the full Vietoris space. No effective decomposition or
classwise selection is assumed or constructed here. -/
theorem validCompactColumn_yields_borel_compacts
    {A : Type u} [Countable A] {P : Type v} [MeasurableSpace P] {X : Type w}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (tag : ℕ → A ⊕ Bool) (basic : A → Set (ℕ×ℕ)) (hm : ∀ a, MeasurableSet (basic a))
    (reader : P × X → NatSyntax) (hr : Measurable reader)
    (negative : Set ((P × X) × Baire)) (p : P)
    (hp : p ∈ ValidCompactColumn tag basic reader negative) :
    ∃ K : X → Compacts Baire, @Measurable X (Compacts Baire) _ (borel _) K ∧
      ∀ x T, (p,x,T) ∈ CompactColumnGraph tag basic reader →
        (K x : Set Baire) = branches T := by
  have hp' (x : X) : reader (p,x) ∉ InvalidDigitReader tag basic ∧
    ∃ z, (reader (p,x),z) ∈ ReadGraph tag basic ∧ ((p,x),z) ∉ CompactReject negative :=
    hp x
  choose z hz hgood using fun x => (hp' x).2
  have hmz : Measurable z := fixedParameter_reader_output_borel tag basic hm
    (fun x => reader (p,x)) (hr.comp (measurable_const.prodMk measurable_id)) z
    (fun x => (hp' x).1) hz
  have hT (x : X) : GoodCompactTree (readTree (z x)) := by
    by_contra! h
    exact hgood x (Or.inl h)
  let F (x : X) : CompactTreeCode := ⟨readTree (z x),hT x⟩
  let : MeasurableSpace (Compacts Baire) := borel _
  have hF : Measurable F := (readTree_continuous.measurable.comp hmz).subtype_mk (h:=hT)
  refine ⟨treeBody ∘ F,treeBody_borel.comp hF,?_⟩
  intro x T h
  obtain ⟨w,hw,hwT⟩ := h
  obtain ⟨v,hv,hu⟩ := validDigitReader_unique tag basic (reader (p,x)) (hp' x).1
  have he : w=z x := (hu w hw).trans (hu _ (hz x)).symm
  change branches (readTree (z x)) = branches T
  rw [← he,hwT]

#print axioms validCompactColumn_yields_borel_compacts
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictBorelBankStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory MeasurableSpace TopologicalSpace
open InvariantsUniversality.CompactIncompatibility
open scoped Classical

section
variable {A : Type u} {P : Type v} [Countable A]
  [MeasurableSpace P]
  (tag : ℕ → A ⊕ Bool) (basic : A → Set (ℕ×ℕ))
  (bank : ℕ → (P×Baire) → NatSyntax)
  (positive negative : Set ((P×Baire)×Baire))

def rawColumnBad (n : ℕ) : Set P :=
  (ValidCompactColumn tag basic (bank n) negative)ᶜ

def rawColumnGraph (n : ℕ) : Set (P×Baire×TreeCode) :=
  CompactColumnGraph tag basic (bank n)

def RawSectionGood (p : P) : Prop :=
  ∀ x : Baire, ({y | ((p,x),y) ∈ positive} : Set Baire).Nonempty ∧
    ∃ K : ℕ → Compacts Baire, {y | ((p,x),y) ∈ positive} = ⋃ n, (K n : Set Baire)

def RawStrictChoice (E : Setoid Baire) (p : P) : Prop :=
  ∃ g : Baire → Baire, Measurable g ∧ (∀ x y, E x y → g x=g y) ∧
    ∀ x, ((p,x),g x) ∈ positive

variable (hm : ∀ a, MeasurableSet (basic a)) (hbank : ∀ n, Measurable (bank n))

include hm hbank in
theorem validBank_has_borel_exhaustion (p : P)
    (hsigns : ∀ x y, ((p,x),y) ∈ negative ↔ ((p,x),y) ∉ positive)
    (hp : p ∈ GoodCoveredField tag basic bank negative positive) :
    ∃ K : ℕ → Baire → Compacts Baire,
      (∀ n, @Measurable Baire (Compacts Baire) _ (borel _) (K n)) ∧
      (∀ n, p ∈ rawColumnBad tag basic bank negative n → ∀ x, (K n x : Set Baire)=∅) ∧
      (∀ n x T, (p,x,T) ∈ rawColumnGraph tag basic bank n →
        p ∉ rawColumnBad tag basic bank negative n → branches T = (K n x : Set Baire)) ∧
      ∀ x, field K x = {y | ((p,x),y) ∈ positive} := by
  classical
  let V (n : ℕ) := p ∈ ValidCompactColumn tag basic (bank n) negative
  have hK (n : ℕ) (h : V n) :=
    validCompactColumn_yields_borel_compacts tag basic hm (bank n) (hbank n) negative p h
  let K (n : ℕ) : Baire → Compacts Baire :=
    if h : V n then Classical.choose (hK n h) else fun _ => ⟨∅,isCompact_empty⟩
  have hM (n : ℕ) (h : V n) : @Measurable Baire (Compacts Baire) _ (borel _) (K n) := by
    simp only [K,dite_eq_left h]
    exact (Classical.choose_spec (hK n h)).1
  have hE (n : ℕ) (h : ¬ V n) (x : Baire) : (K n x : Set Baire) = ∅ := by
    unfold K; rw [dite_eq_right h]; rfl
  have hL (n : ℕ) (h : V n) (x : Baire) (T : TreeCode) (ht : (p,x,T) ∈ rawColumnGraph tag basic bank n) :
      (K n x : Set Baire) = branches T := by
    simp only [K,dite_eq_left h]
    exact (Classical.choose_spec (hK n h)).2 x T ht
  refine ⟨K,?_,hE,fun n x T ht h => (hL n (not_not.mp h) x T ht).symm,?_⟩
  · intro n
    by_cases h : V n
    · exact hM n h
    · rw [show K n = fun _ => ⟨∅,isCompact_empty⟩ by simp [K,h]]
      exact measurable_const
  · intro x
    ext y
    constructor
    · intro hy
      obtain ⟨n,hn⟩ := mem_iUnion.mp hy
      by_cases h : V n
      · obtain ⟨_,⟨T,hT,_⟩,hGood⟩ := (validCompactColumn_exact tag basic (bank n) negative p).mp h x
        have hB : y ∈ branches T := hL n h x T hT ▸ hn
        exact not_not.mp ((hsigns x y).not.mp ((hGood T hT).2 y hB))
      · exact False.elim (hE n h x ▸ hn : y ∈ (∅:Set Baire))
    · intro hy
      obtain ⟨n,h,_,z,hz,hReject⟩ := hp.2 x y hy
      have hB : y ∈ branches (readTree z) := not_not.mp hReject
      exact mem_iUnion.mpr ⟨n,(hL n h x _ ⟨z,hz,rfl⟩).symm ▸ hB⟩

end

#print axioms validBank_has_borel_exhaustion
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictParameterEdgeStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory TopologicalSpace
open InvariantsUniversality.CompactIncompatibility
open scoped Classical

def ParameterEdge {P : Type u} (bad : ℕ → Set P) (edgeEquiv : Set (P × Baire × Baire))
    (graph : ℕ → Set (P × Baire × TreeCode)) : Set (P × (ℕ → Baire)) :=
  {ps | ∀ n, ps.1 ∈ bad n ∨ ∃ (m : ℕ) (j : Fin (m+1) → ℕ) (d : ℕ)
      (A : Fin (m+1) → TreeCode),
    (∀ i, (ps.1,ps.2 (j 0),ps.2 (j i)) ∈ edgeEquiv) ∧
    (∀ i, (ps.1,ps.2 (j i),A i) ∈ graph n) ∧
    ¬ (⋂ i, level (A i) d).Nonempty}

/-- The printed analytic edge predicate, including the exact invalid-column
disjunct, is analytic provided the three intended uniform effective tests
are available. No exhaustion or effective classifier is inferred here. -/
theorem parameterEdge_analytic {P : Type u} [TopologicalSpace P] [PolishSpace P]
    (bad : ℕ → Set P) (edgeEquiv : Set (P × Baire × Baire))
    (graph : ℕ → Set (P × Baire × TreeCode))
    (hb : ∀ n, AnalyticSet (bad n)) (he : AnalyticSet edgeEquiv)
    (hg : ∀ n, AnalyticSet (graph n)) :
    AnalyticSet (ParameterEdge bad edgeEquiv graph) := by
  let B := P × (ℕ → Baire)
  have : SecondCountableTopology B := inferInstanceAs (SecondCountableTopology (P × (ℕ → Baire)))
  have : IsCompletelyMetrizableSpace B :=
    inferInstanceAs (IsCompletelyMetrizableSpace (P × (ℕ → Baire)))
  have : PolishSpace B := by constructor
  let F (n m : ℕ) (j : Fin (m+1) → ℕ) (d : ℕ) : Set (B × (Fin (m+1) → TreeCode)) :=
    {z | (∀ i, (z.1.1,z.1.2 (j 0),z.1.2 (j i)) ∈ edgeEquiv) ∧
      (∀ i, (z.1.1,z.1.2 (j i),z.2 i) ∈ graph n) ∧ ¬ (⋂ i, level (z.2 i) d).Nonempty}
  have hF (n m : ℕ) (j : Fin (m+1) → ℕ) (d : ℕ) : AnalyticSet (F n m j d) := by
    let A := B × (Fin (m+1) → TreeCode)
    have : SecondCountableTopology A :=
      inferInstanceAs (SecondCountableTopology (B × (Fin (m+1) → TreeCode)))
    have : IsCompletelyMetrizableSpace A :=
      inferInstanceAs (IsCompletelyMetrizableSpace (B × (Fin (m+1) → TreeCode)))
    have : PolishSpace A := by constructor
    let x (i : Fin (m+1)) (z : A) := z.1.2 (j i)
    have hx (i : Fin (m+1)) : Continuous (x i) :=
      (continuous_apply (j i)).comp continuous_fst.snd
    let f (i : Fin (m+1)) (z : A) := (z.1.1,x 0 z,x i z)
    let g (i : Fin (m+1)) (z : A) := (z.1.1,x i z,z.2 i)
    have hf (i : Fin (m+1)) : Continuous (f i) := continuous_fst.fst.prodMk ((hx 0).prodMk (hx i))
    have hgg (i : Fin (m+1)) : Continuous (g i) := continuous_fst.fst.prodMk
      ((hx i).prodMk ((continuous_apply i).comp continuous_snd))
    rw [show F n m j d =
      (⋂ i, f i ⁻¹' edgeEquiv) ∩ (⋂ i, g i ⁻¹' graph n) ∩
        (Prod.snd ⁻¹' {A : Fin (m+1) → TreeCode | ¬ (⋂ i, level (A i) d).Nonempty}) by
      ext z; simp only [F,f,g,x,and_assoc,mem_ofPred_eq,mem_iInter,mem_inter_iff,mem_preimage]]
    refine analytic_inter (analytic_inter (AnalyticSet.iInter fun i => he.preimage (hf i))
      (AnalyticSet.iInter fun i => (hg n).preimage (hgg i))) ?_
    exact ((tree_level_empty_test_closed d).preimage continuous_snd).analyticSet
  rw [show ParameterEdge bad edgeEquiv graph =
    ⋂ n, (Prod.fst ⁻¹' bad n) ∪ ⋃ m, ⋃ j : Fin (m+1) → ℕ, ⋃ d, Prod.fst '' (F n m j d)
    by
      ext ps
      simp only [ParameterEdge,mem_ofPred_eq,mem_iInter,mem_iUnion,mem_union,mem_preimage,mem_image]
      constructor
      · intro h n
        rcases h n with h | ⟨m,j,d,A,hA⟩
        · exact Or.inl h
        · exact Or.inr ⟨m,j,d,⟨ps,A⟩,hA,rfl⟩
      · intro h n
        rcases h n with h | ⟨m,j,d,⟨⟨ps',A⟩,hA,hE⟩⟩
        · exact Or.inl h
        · change ps' = ps at hE
          subst ps'
          exact Or.inr ⟨m,j,d,A,hA⟩]
  apply AnalyticSet.iInter
  intro n
  let D : Bool → Set B := fun b => if b then Prod.fst ⁻¹' bad n
      else ⋃ m, ⋃ j : Fin (m+1) → ℕ, ⋃ d, Prod.fst '' (F n m j d)
  have hD (b : Bool) : AnalyticSet (D b) := by
    cases b with
    | true => exact (hb n).preimage continuous_fst
    | false => exact AnalyticSet.iUnion fun m => AnalyticSet.iUnion fun j =>
       AnalyticSet.iUnion fun d => (hF n m j d).image_of_continuous continuous_fst
  convert AnalyticSet.iUnion hD using 1
  ext ps
  simp [D,Bool.exists_bool,or_comm]

/-- Exact fixed-parameter specialization. A bad index is represented by an
empty compact column; good indices give precisely the real branch compacts.
No assumption of an external selector or equality of chosen witnesses is used. -/
theorem parameterEdge_iff_conflict {P : Type u} (bad : ℕ → Set P)
    (edgeEquiv : Set (P × Baire × Baire)) (graph : ℕ → Set (P × Baire × TreeCode))
    (p : P) (E : Setoid Baire) (K : ℕ → Baire → Compacts Baire)
    (he : ∀ x y, (p,x,y) ∈ edgeEquiv ↔ E x y)
    (hb : ∀ n, p∈bad n → ∀ x, (K n x : Set Baire) = ∅)
    (hg : ∀ n, p∉bad n → ∀ x, ∃ A, (p,x,A) ∈ graph n)
    (hc : ∀ n, p∉bad n → ∀ x A, (p,x,A) ∈ graph n →
      GoodCompactTree A ∧ branches A = (K n x : Set Baire))
    (s : ℕ → Baire) :
    (p,s) ∈ ParameterEdge bad edgeEquiv graph ↔ s ∈ conflict E K := by
  constructor
  · intro hp n
    rcases hp n with h | ⟨m,j,d,A,hE,hG,hN⟩
    · refine ⟨0,fun _ => 0,fun _ => E.refl _,?_⟩
      rintro ⟨x,hx⟩
      have hK := mem_iInter.mp hx (0 : Fin 1)
      rw [hb n h] at hK
      exact hK
    · by_cases hn : p∈bad n
      · refine ⟨0,fun _ => 0,fun _ => E.refl _,?_⟩
        rintro ⟨x,hx⟩
        have hK := mem_iInter.mp hx (0 : Fin 1)
        rw [hb n hn] at hK
        exact hK
      · have hk (i : Fin (m+1)) := hc n hn (s (j i)) (A i) (hG i)
        refine ⟨m,j,fun i => (he _ _).mp (hE i),?_⟩
        have h := (tree_intersection_empty_iff_missing_level A (fun i => (hk i).1.1)
          (fun i => (hk i).1.2.1)).mpr ⟨d,hN⟩
        simpa only [show ∀ i, branches (A i) = (K n (s (j i)) : Set Baire) from fun i => (hk i).2] using h
  · intro hs n
    by_cases hn : p∈bad n
    · exact Or.inl hn
    · obtain ⟨m,j,hr,hN⟩ := hs n
      choose A hA using fun i : Fin (m+1) => hg n hn (s (j i))
      have hh (i : Fin (m+1)) := hc n hn (s (j i)) (A i) (hA i)
      have hK : ¬ (⋂ i, branches (A i)).Nonempty := by simpa only [show ∀ i, branches (A i) = (K n (s (j i)) : Set Baire) from fun i => (hh i).2] using hN
      obtain ⟨d,hd⟩ := (tree_intersection_empty_iff_missing_level A (fun i => (hh i).1.1)
        (fun i => (hh i).1.2.1)).mp hK
      exact Or.inr ⟨m,j,d,A,fun i => (he _ _).mpr (hr i),hA,hd⟩

#print axioms parameterEdge_analytic
#print axioms parameterEdge_iff_conflict
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictChoiceStock

namespace InvariantsUniversality.CompactIncompatibility
open Set Function MeasureTheory MeasurableSpace TopologicalSpace
open scoped Topology
open InvariantsUniversality.HKLColoring
open InvariantsUniversality.Transport.AnalyticQuota


section
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MetricSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {E : Setoid X} {K : ℕ → X → Compacts Y}

omit [StandardBorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
theorem compact_conflict_borel (hE : MeasurableSet (graphOf E))
    (hK : ∀ n, @Measurable X (Compacts Y) _ (borel _) (K n)) :
    MeasurableSet (conflict E K) := by
  let : MeasurableSpace (Compacts Y) := borel _
  let : BorelSpace (Compacts Y) := ⟨rfl⟩
  have he : conflict E K = ⋂ n : ℕ, ⋃ m : ℕ, ⋃ j : Fin (m+1) → ℕ,
      (⋂ i, {s : ℕ → X | E (s (j 0)) (s (j i))}) ∩
      {s | (⋂ i, (K n (s (j i)) : Set Y)).Nonempty}ᶜ := by
    ext s
    simp [conflict]
  rw [he]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    MeasurableSet.iUnion fun j => (MeasurableSet.iInter fun i => ?_).inter ?_
  · change MeasurableSet ((fun s : ℕ → X => (s (j 0),s (j i))) ⁻¹' graphOf E)
    exact ((measurable_pi_apply (j 0)).prodMk (measurable_pi_apply (j i))) hE
  · have hm : Measurable (fun (s : ℕ → X) (i : Fin (m+1)) => K n (s (j i))) :=
      measurable_pi_iff.mpr fun i => (hK n).comp (measurable_pi_apply (j i))
    exact (hm (finite_intersection_hit_closed (Y := Y) (m+1)).measurableSet).compl

omit [StandardBorelSpace X] [CompactSpace Y] in
theorem strictChoice_colors (hK : ∀ n, @Measurable X (Compacts Y) _ (borel _) (K n))
    (hS : HasStrictChoice E K) : BorelColorable (conflict E K) := by
  classical
  let : MeasurableSpace (Compacts Y) := borel _
  let : BorelSpace (Compacts Y) := ⟨rfl⟩
  obtain ⟨g,hgm,hgI,hg⟩ := hS
  have hex (x : X) : ∃ n, g x ∈ (K n x : Set Y) := mem_iUnion.mp (hg x)
  let c (x : X) := Nat.find (hex x)
  have hc : Measurable c := measurable_find hex fun n =>
    (hgm.prodMk (hK n)) compact_incidence_closed.measurableSet
  refine ⟨c,hc,fun s hs hmon => ?_⟩
  obtain ⟨n,hn⟩ := hmon
  obtain ⟨m,j,hSame,hBad⟩ := hs n
  apply hBad
  refine ⟨g (s (j 0)),mem_iInter.mpr fun i => ?_⟩
  have h := Nat.find_spec (hex (s (j i)))
  change g (s (j i)) ∈ (K (c (s (j i))) (s (j i)) : Set Y) at h
  rw [hn] at h
  rwa [hgI _ _ (hSame i)]

theorem colors_strictChoice [Nonempty Y] (hE : MeasurableSet (graphOf E))
    (hK : ∀ n, @Measurable X (Compacts Y) _ (borel _) (K n))
    (hKI : ∀ x y, E x y → field K x = field K y)
    (hC : BorelColorable (conflict E K)) : HasStrictChoice E K := by
  classical
  obtain ⟨c,hcm,hc⟩ := hC
  choose n hn using fun a => same_color_good_column hc a
  have hG (a : ℕ) : ∃ g : X → Y, Measurable g ∧ (∀ x y, E x y → g x = g y) ∧
      (∀ x, c x = a → g x ∈ (K (n a) x : Set Y)) := by
    have h := (finite_tests_on_standard_borel_quotient E hE
      (fun _ => K (n a)) (fun _ => c ⁻¹' {a}) (fun _ => hK (n a))
      (fun _ => hcm (measurableSet_singleton a))).mpr
        (fun x m u hu => hn a x m (fun i => (u i).2) hu)
    obtain ⟨g,hgm,hgI,hgK⟩ := h
    exact ⟨g,hgm,hgI,hgK 0⟩
  choose g hgm hgI hg using hG
  have hex (x : X) : ∃ i, g i x ∈ field K x :=
    ⟨c x,mem_iUnion.mpr ⟨n (c x),hg (c x) x rfl⟩⟩
  let j (x : X) := Nat.find (hex x)
  have hjm : Measurable j := measurable_find hex fun a =>
    (measurable_id.prodMk (hgm a)) (fieldGraph_measurable K hK)
  have hjI {x y : X} (hxy : E x y) : j x = j y :=
    Nat.find_congr' fun {i} => by rw [hKI _ _ hxy,hgI i _ _ hxy]
  refine ⟨fun x => g (j x) x,HyperfiniteFlips.measurable_choice_at hjm hgm,?_ ,
    fun x => Nat.find_spec (hex x)⟩
  intro x y hxy
  change g (j x) x = g (j y) y
  rw [hjI hxy,hgI _ _ _ hxy]

end
#print axioms compact_conflict_borel
#print axioms strictChoice_colors
#print axioms colors_strictChoice
end InvariantsUniversality.CompactIncompatibility


-- exact source: IUCompactConflictPolishStock

namespace InvariantsUniversality.CompactIncompatibility
open Set Function MeasureTheory MeasurableSpace TopologicalSpace
open scoped Topology
open InvariantsUniversality.HKLColoring


section
variable {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace Y] [TopologicalSpace Z]

def mapExhaustion (f : Y → Z) (hf : Continuous f) (K : ℕ → X → Compacts Y)
    (n : ℕ) (x : X) : Compacts Z := Compacts.map f hf (K n x)

theorem mapped_field (f : Y → Z) (hf : Continuous f) (K : ℕ → X → Compacts Y) (x : X) :
    field (mapExhaustion f hf K) x = f '' field K x := by
  unfold field mapExhaustion
  rw [image_iUnion]
  rfl

omit [TopologicalSpace Y] [TopologicalSpace Z] in
theorem map_intersection_nonempty_iff (f : Y → Z) (hf : Injective f)
    (m : ℕ) (A : Fin (m+1) → Set Y) :
    (⋂ i, f '' A i).Nonempty ↔ (⋂ i, A i).Nonempty := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,_,hyz⟩ := mem_iInter.mp hz 0
    refine ⟨y,mem_iInter.mpr fun i => ?_⟩
    obtain ⟨v,hv,hvZ⟩ := mem_iInter.mp hz i
    exact hf (hvZ.trans hyz.symm) ▸ hv
  · rintro ⟨y,hy⟩
    exact ⟨f y,mem_iInter.mpr fun i => ⟨y,mem_iInter.mp hy i,rfl⟩⟩

theorem mapped_conflict (f : Y → Z) (hfc : Continuous f) (hf : Injective f)
    (E : Setoid X) (K : ℕ → X → Compacts Y) :
    conflict E (mapExhaustion f hfc K) = conflict E K := by
  ext s
  simp only [conflict,mem_ofPred_eq]
  exact forall_congr' fun n => exists_congr fun m => exists_congr fun j =>
    and_congr_right fun _ =>
      not_congr (map_intersection_nonempty_iff f hf m (fun i => (K n (s (j i)) : Set Y)))

end

/-- The first exact assertion of Compact incompatibility (Theorem 9.6.1),
for the original arbitrary Polish output and arbitrary compact exhaustion.
The independent fixed-hypergraph and raw-code claims are not assumed here. -/
theorem compact_incompatibility_coloring
    {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (E : Setoid X) (hE : MeasurableSet (graphOf E)) (K : ℕ → X → Compacts Y)
    (hK : ∀ n, @Measurable X (Compacts Y) _ (borel _) (K n))
    (hKI : ∀ x y, E x y → field K x = field K y) :
    MeasurableSet (conflict E K) ∧ (HasStrictChoice E K ↔ BorelColorable (conflict E K)) := by
  classical
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨f,hf⟩ : ∃ f : Y → ℕ → Set.Icc (0 : ℝ) 1, Topology.IsEmbedding f :=
    Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := Y)
  let Z := ℕ → Set.Icc (0 : ℝ) 1
  let : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  have hfm : Measurable f := hf.continuous.measurable
  have hfeb : MeasurableEmbedding f := hfm.measurableEmbedding hf.injective
  let K' := mapExhaustion f hf.continuous K
  have hmK : ∀ n, @Measurable X (Compacts Z) _ (borel _) (K' n) := by
    let : MeasurableSpace (Compacts Y) := borel _
    let : BorelSpace (Compacts Y) := ⟨rfl⟩
    let : MeasurableSpace (Compacts Z) := borel _
    let : BorelSpace (Compacts Z) := ⟨rfl⟩
    exact fun n => hf.continuous.compacts_map.measurable.comp (hK n)
  have hKi (x y : X) (hx : E x y) : field K' x = field K' y := by
    rw [mapped_field, mapped_field,hKI _ _ hx]
  have he : conflict E K' = conflict E K := mapped_conflict f hf.continuous hf.injective E K
  rw [← he]
  refine ⟨compact_conflict_borel hE hmK, ?_⟩
  constructor
  · rintro ⟨g,hgm,hgi,hg⟩
    apply strictChoice_colors hmK
    refine ⟨f ∘ g,hfm.comp hgm,fun x y h => congrArg f (hgi _ _ h),fun x => ?_⟩
    rw [mapped_field]
    exact ⟨g x,hg x,rfl⟩
  · intro hc
    obtain ⟨g,hgm,hgi,hg⟩ := colors_strictChoice hE hmK hKi hc
    have hr (x : X) : g x ∈ range f := by
      have h := hg x
      rw [mapped_field] at h
      exact image_subset_range _ _ h
    let g' (x : X) := hfeb.equivRange.symm (⟨g x,hr x⟩ : range f)
    have hgm' : Measurable g' := hfeb.equivRange.symm.measurable.comp hgm.subtype_mk
    refine ⟨g',hgm',?_,?_⟩
    · intro x y h
      exact congrArg hfeb.equivRange.symm (Subtype.ext (hgi _ _ h))
    · intro x
      have h := hg x
      rw [mapped_field] at h
      obtain ⟨y,hy,e⟩ := h
      have hh : f (g' x) = g x := by
        simpa only [g',MeasurableEmbedding.equivRange_apply] using
          congrArg Subtype.val (hfeb.equivRange.apply_symm_apply (⟨g x,hr x⟩ : range f))
      exact hf.injective (hh.trans e.symm) ▸ hy

#print axioms compact_incompatibility_coloring
end InvariantsUniversality.CompactIncompatibility


-- exact source: IULecomteSourceNoncolorableStock

namespace InvariantsUniversality.CompactIncompatibility
open Set Filter Function MeasureTheory
open scoped Topology

abbrev Baire := ℕ → ℕ

/-- Length n is enforced by reading exactly the first n entries of q n. -/
def DenseStemSchedule (q : ℕ → Baire) : Prop :=
  ∀ k : ℕ, ∀ x : Baire, ∃ n ≥ k, ∀ i < k, q n i = x i

def stem (q : ℕ → Baire) (n b : ℕ) : Baire :=
  fun i => if i < n then q n i else if i = n then b else 0

def branch (q : ℕ → Baire) (n b : ℕ) (z : Baire) : Baire :=
  fun i => if i < n + 1 then stem q n b i else z (i - (n + 1))

def stableDomain (q : ℕ → Baire) : Set Baire :=
  ⋂ m : ℕ, ⋃ n ≥ m, PiNat.cylinder (stem q n 0) (n+1)

/-- Lecomte's graph on its actual dense Gδ domain, not all of Baire space. -/
def lecomteEdges (q : ℕ → Baire) : Set (ℕ → stableDomain q) :=
  {s | ∃ (n : ℕ) (z : Baire), ∀ i, (s i).val = branch q n i z}

theorem branch_continuous (q : ℕ → Baire) (n b : ℕ) :
    Continuous (branch q n b) := by
  refine continuous_pi fun i => ?_
  by_cases h : i < n + 1
  · simpa only [branch,ite_eq_left h] using continuous_const
  · simpa only [branch,ite_eq_right h] using continuous_apply (i - (n+1))

private theorem prefix_neighbourhood {U : Set Baire} (hU : IsOpen U)
    {x : Baire} (hx : x ∈ U) :
    ∃ n, PiNat.cylinder x n ⊆ U := by
  obtain ⟨_,⟨y,n,rfl⟩,hy,hS⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open hx hU
  refine ⟨n,fun z hz => hS (PiNat.mem_cylinder_iff.mpr fun i hi => ?_)⟩
  exact (PiNat.mem_cylinder_iff.mp hz i hi).trans (PiNat.mem_cylinder_iff.mp hy i hi)

theorem branch_isOpenMap (q : ℕ → Baire) (n b : ℕ) :
    IsOpenMap (branch q n b) := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨k,hk⟩ := prefix_neighbourhood hU hz
  refine Filter.mem_of_superset
    ((PiNat.isOpen_cylinder (fun _ => ℕ) (branch q n b z) ((n+1)+k)).mem_nhds
      (PiNat.mem_cylinder_iff.mpr fun _ _ => rfl)) ?_
  intro y hy
  let t : Baire := fun i => y (i + (n+1))
  have ht : t ∈ U := hk (PiNat.mem_cylinder_iff.mpr fun i hi => by
    have his : i+(n+1) < (n+1)+k := by omega
    have e := PiNat.mem_cylinder_iff.mp hy (i+(n+1)) his
    simpa [t,branch,(show ¬ i+(n+1) < n+1 by omega)] using e)
  refine ⟨t,ht,funext fun i => ?_⟩
  by_cases hi : i < n+1
  · have e := PiNat.mem_cylinder_iff.mp hy i (by omega)
    simpa only [branch,ite_eq_left hi] using e.symm
  · simp [t,branch,hi,Nat.sub_add_cancel (not_lt.mp hi)]

theorem stableDomain_measurable (q : ℕ → Baire) :
    MeasurableSet (stableDomain q) := MeasurableSet.iInter fun m =>
  MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun (_ : m ≤ n) =>
    (PiNat.isOpen_cylinder (fun _ => ℕ) (stem q n 0) (n+1)).measurableSet

theorem stableDomain_residual {q : ℕ → Baire} (hq : DenseStemSchedule q) :
    stableDomain q ∈ residual Baire := by
  apply residual_of_dense_Gδ
  · exact .iInter fun m => (isOpen_iUnion fun n => isOpen_iUnion fun (_ : m ≤ n) =>
      PiNat.isOpen_cylinder (fun _ => ℕ) (stem q n 0) (n+1)).isGδ
  · apply dense_iInter_of_isOpen
    · exact fun m => isOpen_iUnion fun n => isOpen_iUnion fun (_ : m ≤ n) =>
        PiNat.isOpen_cylinder (fun _ => ℕ) (stem q n 0) (n+1)
    · intro m
      apply dense_iff_inter_open.mpr
      intro U hU hUne
      obtain ⟨x,hx⟩ := hUne
      obtain ⟨k,hk⟩ := prefix_neighbourhood hU hx
      obtain ⟨n,hn,hnx⟩ := hq (max m k) x
      refine ⟨stem q n 0,hk (PiNat.mem_cylinder_iff.mpr fun i hi => ?_),
        mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨(le_max_left _ _).trans hn,
          PiNat.mem_cylinder_iff.mpr fun _ _ => rfl⟩⟩⟩
      have hn' : i < n := hi.trans_le ((le_max_right _ _).trans hn)
      simp only [stem,ite_eq_left hn']
      exact hnx i (hi.trans_le (le_max_right _ _))

/-- The actual source obstruction has no countable Borel coloring. -/
theorem lecomte_not_borel_colorable {q : ℕ → Baire} (hq : DenseStemSchedule q) :
    ¬ BorelColorable (lecomteEdges q) := by
  classical
  rintro ⟨c,hcm,hc⟩
  let G := stableDomain q
  let D (i : ℕ) : Set Baire := Subtype.val '' (c ⁻¹' {i})
  have hDm (i : ℕ) : MeasurableSet (D i) :=
    (MeasurableEmbedding.subtype_coe (stableDomain_measurable q)).measurableSet_image'
      (hcm (measurableSet_singleton i))
  have hCov : G = ⋃ i, D i := by
    ext z
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨c ⟨z,h⟩,⟨⟨z,h⟩,rfl,rfl⟩⟩
    · intro h
      obtain ⟨_,⟨x,_,rfl⟩⟩ := mem_iUnion.mp h
      exact x.property
  have hex : ∃ a, ¬ IsMeagre (D a) := by
    by_contra! hn
    have hm : IsMeagre G := hCov ▸ isMeagre_iUnion hn
    have he : ∀ᶠ x in residual Baire, x ∈ G := stableDomain_residual hq
    obtain ⟨x,hx,hnx⟩ := (dense_of_mem_residual (he.and hm)).nonempty
    exact hnx hx
  obtain ⟨a,ha⟩ := hex
  obtain ⟨U,hU,hD⟩ := (hDm a).residualEq_isOpen
  have hD' := eventuallyEqSet_iff.mp hD
  have hUne : U.Nonempty := by
    by_contra hn
    apply ha
    filter_upwards [hD'] with x hx using fun dx => hn ⟨x,hx.mp dx⟩
  have hbad : IsMeagre (U \ D a) := by
    filter_upwards [hD'] with x hx using fun h => h.2 (hx.mpr h.1)
  obtain ⟨x,hx⟩ := hUne
  obtain ⟨k,hk⟩ := prefix_neighbourhood hU hx
  obtain ⟨n,hn,hnx⟩ := hq k x
  have hAll (i : ℕ) : ∀ᶠ z : Baire in residual Baire, branch q n i z ∈ D a := by
    have he := hbad.preimage_of_isOpenMap (branch_continuous q n i) (branch_isOpenMap q n i)
    filter_upwards [he] with z hz
    have hU' : branch q n i z ∈ U := hk (PiNat.mem_cylinder_iff.mpr fun j hj => by
      have hlt := hj.trans_le hn
      simp only [branch,stem,ite_eq_left (hlt.trans (Nat.lt_succ_self _)),ite_eq_left hlt]
      exact hnx j hj)
    by_contra h
    exact hz ⟨hU',h⟩
  obtain ⟨z,hz⟩ := (dense_of_mem_residual (eventually_countable_forall.mpr hAll)).nonempty
  have hs (i : ℕ) : ∃ x : G, c x = a ∧ x.val = branch q n i z := hz i
  choose s hsa hsz using hs
  exact hc s ⟨n,z,hsz⟩ ⟨a,hsa⟩

#print axioms lecomte_not_borel_colorable
end InvariantsUniversality.CompactIncompatibility


-- exact source: IULecomteObstructionStock

namespace InvariantsUniversality.CompactIncompatibility
open Set Function MeasureTheory TopologicalSpace
open scoped Topology
open InvariantsUniversality.HKLColoring


theorem lecomte_obstruction_no_strict_choice {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {E : Setoid X} (hE : MeasurableSet (graphOf E)) {K : ℕ → X → Compacts Y}
    (hK : ∀ n, @Measurable X (Compacts Y) _ (borel _) (K n))
    (hKI : ∀ x y, E x y → field K x = field K y)
    {q : ℕ → Baire} (hq : DenseStemSchedule q)
    (f : stableDomain q → X) (hf : Continuous f)
    (hEdge : ∀ s ∈ lecomteEdges q, f ∘ s ∈ conflict E K) :
    ¬ HasStrictChoice E K := by
  intro hS
  obtain ⟨c,hc,hcc⟩ := ((compact_incompatibility_coloring E hE K hK hKI).2.mp hS)
  exact lecomte_not_borel_colorable hq ⟨c ∘ f,hc.comp hf.measurable,
    fun s hs hBad => hcc (f ∘ s) (hEdge s hs) hBad⟩

#print axioms lecomte_obstruction_no_strict_choice
end InvariantsUniversality.CompactIncompatibility


-- exact source: IULecomteForwardGridStock

namespace InvariantsUniversality.CompactIncompatibility.LecomteGrid
open Set Function
open scoped Classical


abbrev Node (n : ℕ) := {w : List ℕ // w.length = n}

def castNode {m n : ℕ} (h : m = n) (w : Node m) : Node n :=
  ⟨w.val,w.property.trans h⟩

def push {n : ℕ} (w : Node n) (i : ℕ) : Node (n+1) :=
  ⟨w.val ++ [i],by simp [w.property]⟩

def trunc {n : ℕ} (w : Node (n+1)) : Node n :=
  ⟨w.val.take n,by simp [w.property]⟩

def last {n : ℕ} (w : Node (n+1)) : ℕ := w.val[n]?.getD 0

@[simp] theorem trunc_push {n : ℕ} (w : Node n) (i : ℕ) : trunc (push w i) = w := by
  apply Subtype.ext
  simp [trunc,push,w.property]

@[simp] theorem last_push {n : ℕ} (w : Node n) (i : ℕ) : last (push w i) = i := by
  simp [last,push, w.property]

def edgeNode {n k : ℕ} (s : Node n) (i : ℕ) (t : Node k) : Node (n+1+k) :=
  ⟨s.val ++ [i] ++ t.val,by simp [s.property,t.property]; omega⟩

def firstLevel (q : ℕ → Baire) (n : ℕ) : Node n :=
  ⟨List.ofFn (fun i : Fin n => q n i),by simp⟩

theorem push_edgeNode {l n k : ℕ} (h : n+1+k = l) (s : Node n)
    (i : ℕ) (t : Node k) (j : ℕ) :
    push (castNode h (edgeNode s i t)) j =
      castNode (congrArg (·+1) h) (edgeNode s i (push t j)) := by
  apply Subtype.ext
  simp [push,castNode,edgeNode,List.append_assoc]

def rawOldEdge {X : Type u} {l n k : ℕ} (h : n+1+k = l)
    (q : ℕ → Baire) (a : Node l → X) (t : Node k) : ℕ → X :=
  fun i => a (castNode h (edgeNode (firstLevel q n) i t))

def GoodLevel {X : Type u} (q : ℕ → Baire) (l : ℕ)
    (V : Node l → Set X) (W : ℕ → ∀ k : ℕ, Node k → Set (ℕ → X))
    (a : Node l → X) : Prop :=
  (∀ w, a w ∈ V w) ∧
    ∀ n k (hnk : n+1+k = l) (t : Node k), rawOldEdge hnk q a t ∈ W n k t

def projectedLevel {X : Type u} (q : ℕ → Baire) (l : ℕ)
    (V : Node l → Set X) (W : ℕ → ∀ k : ℕ, Node k → Set (ℕ → X)) : Set X :=
  {x | ∃ a, GoodLevel q l V W a ∧ a (firstLevel q l) = x}

/-- Literal countably-wide successor projection in Lecomte Theorem 1.6.
The new edge is prescribed at the active stem; all old edge columns on all
last digits survive. No analyticity, noncolorability, or shrinking assertion
is imported as an output of this local selection fact. -/
theorem successor_with_prescribed_edge {X : Type u} (q : ℕ → Baire) (l : ℕ)
    (V : Node l → Set X) (W : ℕ → ∀ k : ℕ, Node k → Set (ℕ → X))
    (e : ℕ → X) (he : ∀ i, e i ∈ projectedLevel q l V W) :
    ∃ b : Node (l+1) → X,
      (∀ w i, b (push w i) ∈ V w) ∧
      (∀ n k (h : n+1+k=l) (t : Node k) (j : ℕ),
        rawOldEdge (n := n) (k := k+1) (l := l+1) (congrArg (·+1) h) q b (push t j) ∈ W n k t) ∧
      ∀ i, b (push (firstLevel q l) i) = e i := by
  choose a ha hroot using he
  let b (p : Node (l+1)) := a (last p) (trunc p)
  have hRead (w : Node l) (i : ℕ) : b (push w i) = a i w := by
    simp [b]
  refine ⟨b,fun w i => by rw [hRead]; exact (ha i).1 w,?_,fun i => (hRead _ i).trans (hroot i)⟩
  intro n k h t j
  have eEq : rawOldEdge (n := n) (k := k+1) (l := l+1) (congrArg (·+1) h) q b (push t j) = rawOldEdge h q (a j) t := by
    funext i
    unfold rawOldEdge
    rw [← push_edgeNode h, hRead]
  rw [eEq]
  exact (ha j).2 _ _ h t

#print axioms successor_with_prescribed_edge
end InvariantsUniversality.CompactIncompatibility.LecomteGrid


-- exact source: IULecomteLiftedGridStock

namespace InvariantsUniversality.CompactIncompatibility.LecomteGrid
open Set Function
open scoped Classical

section
variable {P : Type u} {Q : Type v} {X : Type w}

structure LiftLevel (q : ℕ → Baire) (l : ℕ) (v : P → X) (e : Q → ℕ → X)
    (V : Node l → Set P) (U : ℕ → ∀ k : ℕ, Node k → Set Q) where
  vertex : Node l → P
  edge : ∀ n k, n+1+k=l → Node k → Q
  vertex_mem : ∀ t, vertex t ∈ V t
  edge_mem : ∀ n k h t, edge n k h t ∈ U n k t
  commute : ∀ n k h t, e (edge n k h t) = rawOldEdge h q (v ∘ vertex) t

def LiftProjection (q : ℕ → Baire) (l : ℕ) (v : P → X) (e : Q → ℕ → X)
    (V : Node l → Set P) (U : ℕ → ∀ k : ℕ, Node k → Set Q) : Set X :=
  {x | ∃ a : LiftLevel q l v e V U, v (a.vertex (firstLevel q l)) = x}

def inheritEdgeCells (U : ℕ → ∀ k : ℕ, Node k → Set Q) :
    ℕ → ∀ k : ℕ, Node k → Set Q
  | _, 0, _ => univ
  | n, k+1, t => U n k (trunc t)

@[simp] theorem push_last_trunc {n : ℕ} (t : Node (n+1)) :
    push (trunc t) (last t) = t := by
  apply Subtype.ext
  have hget : t.val[n]? = some (t.val[n]'(by simp [t.property])) :=
    List.getElem?_eq_getElem (by simp [t.property])
  simp only [push,trunc,last,hget,Option.getD_some]
  have hsplit := List.take_append_drop n t.val
  have hd : (t.val.drop n).length = 1 := by simp [t.property]
  have he : t.val.drop n = [t.val[n]'(by simp [t.property])] := by
    cases hh : t.val.drop n with
    | nil => simp [hh] at hd
    | cons a l =>
      have hl : l = [] := List.length_eq_zero_iff.mp (by simpa [hh] using hd)
      subst l
      have hhead := congrArg (fun z : List ℕ => z[0]?) hh
      rw [List.getElem?_drop] at hhead
      simpa [hget] using hhead.symm
  simpa only [he] using hsplit

/-- Chosen analytic witnesses persist for every old edge, including all
copies on the next digit. Only the new edge takes the newly chosen witness. -/
theorem successor_with_lift_bank (q : ℕ → Baire) (l : ℕ)
    (v : P → X) (e : Q → ℕ → X)
    (V : Node l → Set P) (U : ℕ → ∀ k : ℕ, Node k → Set Q)
    (b : Q) (a : ℕ → LiftLevel q l v e V U)
    (ha : ∀ i, v ((a i).vertex (firstLevel q l)) = e b i) :
    ∃ z : LiftLevel q (l+1) v e (fun t => V (trunc t)) (inheritEdgeCells U),
      (z.edge l 0 (by simp) ⟨[],rfl⟩ = b) ∧
      ∀ t : Node (l+1), z.vertex t = (a (last t)).vertex (trunc t) := by
  let p (t : Node (l+1)) := (a (last t)).vertex (trunc t)
  have hp (t : Node l) (i : ℕ) : p (push t i) = (a i).vertex t := by simp [p]
  have rootEq (t : Node 0) : t.val = [] := List.length_eq_zero_iff.mp t.property
  let nextEdge (n k : ℕ) (h : n+1+k=l+1) (t : Node k) : Q :=
    match k with
    | 0 => b
    | j+1 => (a (last t)).edge n j (by omega) (trunc t)
  refine ⟨⟨p,nextEdge,fun t => (a (last t)).vertex_mem _,?_,?_⟩,rfl,fun _ => rfl⟩
  · intro n k h t
    cases k with
    | zero => trivial
    | succ j => exact (a (last t)).edge_mem _ _ (by omega) _
  · intro n k h t
    cases k with
    | zero =>
      have hl : n=l := by omega
      subst n
      funext i
      have ht : castNode h (edgeNode (firstLevel q l) i t) = push (firstLevel q l) i := by
        apply Subtype.ext
        simp [castNode,edgeNode,push,rootEq t]
      change e b i = v (p (castNode h (edgeNode (firstLevel q l) i t)))
      rw [ht,hp]
      exact (ha i).symm
    | succ j =>
      have h' : n+1+j=l := by omega
      funext i
      have ht : castNode h (edgeNode (firstLevel q n) i t) =
          push (castNode h' (edgeNode (firstLevel q n) i (trunc t))) (last t) := by
        rw [push_edgeNode h',push_last_trunc]
      change e ((a (last t)).edge n j h' (trunc t)) i =
        v (p (castNode h (edgeNode (firstLevel q n) i t)))
      rw [ht,hp,(a (last t)).commute]
      rfl

theorem successor_with_analytic_witness (q : ℕ → Baire) (l : ℕ)
    (v : P → X) (e : Q → ℕ → X)
    (V : Node l → Set P) (U : ℕ → ∀ k : ℕ, Node k → Set Q)
    (b : Q) (hb : ∀ i, e b i ∈ LiftProjection q l v e V U) :
    ∃ a : LiftLevel q (l+1) v e (fun z => V (trunc z)) (inheritEdgeCells U),
      a.edge l 0 (by simp) ⟨[],rfl⟩ = b := by
  choose a ha using hb
  obtain ⟨out,hout,_⟩ := successor_with_lift_bank q l v e V U b a ha
  exact ⟨out,hout⟩

end

#print axioms successor_with_lift_bank
#print axioms successor_with_analytic_witness
end InvariantsUniversality.CompactIncompatibility.LecomteGrid


-- exact source: IUCompactConflictStripIdealStock

namespace InvariantsUniversality.CompactIncompatibility
open Set Function MeasureTheory
open scoped Classical

section
variable {X : Type u} [MeasurableSpace X] (H : Set (ℕ → X))

def Small (A : Set X) : Prop :=
  ∃ C : ℕ → Set X, (∀ n, MeasurableSet (C n) ∧ Independent H (C n)) ∧ A ⊆ ⋃ n, C n

theorem Small.mono {A B : Set X} (h : Small H B) (hle : A ⊆ B) : Small H A := by
  obtain ⟨C,hC,hsub⟩ := h
  exact ⟨C,hC,hle.trans hsub⟩

theorem Small.empty : Small H ∅ :=
  ⟨fun _ => ∅,fun _ => ⟨MeasurableSet.empty,fun _ _ hs => hs 0⟩,empty_subset _⟩

theorem Small.of_independent {A : Set X} (hA : MeasurableSet A) (hI : Independent H A) :
    Small H A := ⟨fun _ => A,fun _ => ⟨hA,hI⟩,subset_iUnion (fun _ : ℕ => A) 0⟩

theorem Small.iUnion {J : Type*} [Countable J] (A : J → Set X) (hA : ∀ j, Small H (A j)) :
    Small H (⋃ j, A j) := by
  classical
  cases isEmpty_or_nonempty J with
  | inl hJ =>
    rw [iUnion_of_empty]
    exact Small.empty H
  | inr hJ =>
    choose C hC hsub using hA
    obtain ⟨b,hb⟩ := exists_surjective_nat (J × ℕ)
    refine ⟨fun n => C (b n).1 (b n).2,fun n => hC _ _,?_⟩
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hsub j hj)
    obtain ⟨n,hn⟩ := hb (j,k)
    exact mem_iUnion.mpr ⟨n,by simpa only [hn] using hk⟩

theorem Small.union {A B : Set X} (ha : Small H A) (hb : Small H B) : Small H (A ∪ B) := by
  let C : Bool → Set X := fun b => if b then A else B
  have hC (b : Bool) : Small H (C b) := by cases b <;> simp [C,ha,hb]
  convert Small.iUnion H C hC using 1
  ext x
  simp [C, Bool.exists_bool, or_comm]

theorem Small.borel_hull {A : Set X} (hA : Small H A) :
    ∃ B : Set X, MeasurableSet B ∧ Small H B ∧ A ⊆ B := by
  obtain ⟨C,hC,hAC⟩ := hA
  exact ⟨⋃ n, C n,MeasurableSet.iUnion fun n => (hC n).1,⟨C,hC,Subset.rfl⟩,hAC⟩

theorem small_univ_iff_colorable : Small H univ ↔ BorelColorable H := by
  constructor
  · rintro ⟨C,hC,hsub⟩
    have hit (x : X) : ∃ n, x ∈ C n := mem_iUnion.mp (hsub (mem_univ x))
    let c (x : X) := Nat.find (hit x)
    have hc (i : ℕ) : {x | c x = i} = C i ∩ (⋂ j < i, (C j)ᶜ) := by
      ext x
      exact (Nat.find_eq_iff _).trans (by simp)
    have hm : Measurable c := by
      apply measurable_to_countable'
      intro i
      change MeasurableSet {x | c x = i}
      rw [hc]
      exact (hC i).1.inter (MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => (hC j).1.compl)
    refine ⟨c,hm,fun s hs hm => ?_⟩
    obtain ⟨i,hi⟩ := hm
    exact (hC i).2 s hs (fun j => hi j ▸ Nat.find_spec (hit (s j)))
  · rintro ⟨c,hc,hmono⟩
    refine ⟨fun n => c ⁻¹' {n},fun n => ⟨hc (measurableSet_singleton n),?_⟩,?_⟩
    · intro s hs h
      exact hmono s hs ⟨n,fun i => h i⟩
    · exact fun x _ => mem_iUnion.mpr ⟨c x,rfl⟩

def StripSmall {J : Type v} {Z : Type w} (F : J → Z → X) (A : Set Z) : Prop :=
  ∃ D : J → Set X, (∀ j, MeasurableSet (D j) ∧ Small H (D j)) ∧
    ∀ z ∈ A, ∃ j, F j z ∈ D j

theorem StripSmall.mono {J : Type v} {Z : Type w} {F : J → Z → X} {A B : Set Z}
    (h : StripSmall H F B) (hab : A ⊆ B) : StripSmall H F A := by
  obtain ⟨D,hD,hB⟩ := h
  exact ⟨D,hD,fun z hz => hB z (hab hz)⟩

theorem StripSmall.iUnion {J : Type v} {Z : Type w} (F : J → Z → X)
    {I : Type*} [Countable I] (A : I → Set Z) (hA : ∀ i, StripSmall H F (A i)) :
    StripSmall H F (⋃ i, A i) := by
  choose D hD hCover using hA
  refine ⟨fun j => ⋃ i, D i j,fun j => ⟨MeasurableSet.iUnion fun i => (hD i j).1,
    Small.iUnion H _ fun i => (hD i j).2⟩,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  obtain ⟨j,hj⟩ := hCover i z hi
  exact ⟨j,mem_iUnion.mpr ⟨i,hj⟩⟩

theorem strip_positive_projection_avoiding {J : Type v} {Z : Type w}
    (F : J → Z → X) (A : Set Z) (hA : ¬ StripSmall H F A)
    (j : J) (D : J → Set X) (hD : ∀ i, MeasurableSet (D i) ∧ Small H (D i)) :
    ¬ Small H (F j '' {z ∈ A | ∀ i, F i z ∉ D i}) := by
  classical
  intro h
  obtain ⟨B,hBm,hBs,hsub⟩ := Small.borel_hull H h
  let G (i : J) : Set X := D i ∪ if i=j then B else ∅
  have hG (i : J) : MeasurableSet (G i) ∧ Small H (G i) := by
    by_cases hi : i=j
    · simpa [G,hi] using And.intro ((hD i).1.union hBm) (Small.union H (hD i).2 hBs)
    · simpa [G,hi] using hD i
  refine hA ⟨G,hG,?_⟩
  intro z hz
  by_cases hf : ∀ i, F i z ∉ D i
  · exact ⟨j,Or.inr (by simpa [G] using hsub ⟨z,⟨hz,hf⟩,rfl⟩)⟩
  · push Not at hf
    obtain ⟨i,hi⟩ := hf
    exact ⟨i,Or.inl hi⟩

end

#print axioms small_univ_iff_colorable
#print axioms StripSmall.iUnion
#print axioms strip_positive_projection_avoiding
end InvariantsUniversality.CompactIncompatibility


-- exact source: IULecomtePositiveGridStock

namespace InvariantsUniversality.CompactIncompatibility.LecomteGrid
open Set Function MeasureTheory TopologicalSpace
open scoped Classical

abbrev EdgeAt (l : ℕ) := Σ n k : ℕ, {_t : Node k // n+1+k=l}

abbrev Buffer (l : ℕ) := (Node l → Baire) × (EdgeAt l → Baire)

section
variable {X : Type u} (q : ℕ → Baire) (l : ℕ) (v : Baire → X) (e : Baire → ℕ → X)
    (V : Node l → Set Baire) (U : ℕ → ∀ k : ℕ, Node k → Set Baire)

def buffers : Set (Buffer l) :=
  {z | (∀ t, z.1 t ∈ V t) ∧ (∀ a, z.2 a ∈ U a.1 a.2.1 a.2.2.val) ∧
    ∀ a, e (z.2 a) = rawOldEdge a.2.2.property q (v ∘ z.1) a.2.2.val}

def asBuffer (a : LiftLevel q l v e V U) : Buffer l :=
  ⟨a.vertex,fun t => a.edge t.1 t.2.1 t.2.2.property t.2.2.val⟩

theorem asBuffer_mem (a : LiftLevel q l v e V U) :
    asBuffer q l v e V U a ∈ buffers q l v e V U :=
  ⟨a.vertex_mem,fun t => a.edge_mem t.1 t.2.1 t.2.2.property t.2.2.val,
    fun t => a.commute t.1 t.2.1 t.2.2.property t.2.2.val⟩

def fromBuffer (z : Buffer l) (hz : z ∈ buffers q l v e V U) : LiftLevel q l v e V U :=
  ⟨z.1,fun n k h t => z.2 ⟨n,k,t,h⟩,hz.1,
    fun n k h t => hz.2.1 ⟨n,k,t,h⟩,fun n k h t => hz.2.2 ⟨n,k,t,h⟩⟩

def pointRead (t : Node l) (z : Buffer l) : X := v (z.1 t)

theorem buffers_closed [TopologicalSpace X] [T2Space X]
    (hv : Continuous v) (he : Continuous e)
    (hV : ∀ t, IsClosed (V t)) (hU : ∀ n k t, IsClosed (U n k t)) :
    IsClosed (buffers q l v e V U) := by
  rw [show buffers q l v e V U =
    (⋂ t : Node l, (fun z : Buffer l => z.1 t) ⁻¹' V t) ∩
    (⋂ a : EdgeAt l, (fun z : Buffer l => z.2 a) ⁻¹' U a.1 a.2.1 a.2.2.val) ∩
    (⋂ a : EdgeAt l, {z : Buffer l |
      e (z.2 a) = rawOldEdge a.2.2.property q (v ∘ z.1) a.2.2.val}) by
    ext z
    simp [buffers,and_assoc]]
  refine ((isClosed_iInter fun t => (hV t).preimage ((continuous_apply t).comp
    continuous_fst)).inter (isClosed_iInter fun a => (hU _ _ _).preimage
    ((continuous_apply a).comp continuous_snd))).inter (isClosed_iInter fun a => ?_)
  refine isClosed_eq (he.comp ((continuous_apply a).comp continuous_snd)) (continuous_pi fun i => ?_)
  exact hv.comp ((continuous_apply (castNode a.2.2.property
    (edgeNode (firstLevel q a.1) i a.2.2.val))).comp continuous_fst)

theorem avoided_projection_analytic [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (hv : Continuous v) (he : Continuous e)
    (hV : ∀ t, IsClosed (V t)) (hU : ∀ n k t, IsClosed (U n k t))
    (D : Node l → Set X) (hD : ∀ t, MeasurableSet (D t)) :
    AnalyticSet (pointRead l v (firstLevel q l) ''
      {z ∈ buffers q l v e V U | ∀ t, pointRead l v t z ∉ D t}) := by
  let : SecondCountableTopology (Buffer l) := inferInstanceAs
    (SecondCountableTopology ((Node l → Baire) × (EdgeAt l → Baire)))
  let : IsCompletelyMetrizableSpace (Buffer l) := inferInstanceAs
    (IsCompletelyMetrizableSpace ((Node l → Baire) × (EdgeAt l → Baire)))
  let : PolishSpace (Buffer l) := by constructor
  let : MeasurableSpace (Buffer l) := borel _
  let : BorelSpace (Buffer l) := ⟨rfl⟩
  have hF (t : Node l) : Continuous (pointRead l v t) :=
    hv.comp ((continuous_apply t).comp continuous_fst)
  have hA : MeasurableSet {z ∈ buffers q l v e V U | ∀ t, pointRead l v t z ∉ D t} := by
    rw [show {z ∈ buffers q l v e V U | ∀ t, pointRead l v t z ∉ D t} =
      buffers q l v e V U ∩ ⋂ t : Node l, pointRead l v t ⁻¹' (D t)ᶜ by aesop]
    exact (buffers_closed q l v e V U hv he hV hU).measurableSet.inter
      (MeasurableSet.iInter fun t => (hF t).measurable (hD t).compl)
  exact hA.analyticSet.image_of_continuous (hF _)

end

section
variable {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]

/-- A genuinely positive grid has a positive full successor. The proof rules
out one arbitrary bank of proposed bad strips at a time; no effective
enumeration of Borel sets and no countable choice of colorings is presumed. -/
theorem positive_spreads_to_successor (H : Set (ℕ → X))
    (hReflection : ∀ B : Set X, AnalyticSet B → Independent H B → Small H B)
    (q : ℕ → Baire) (l : ℕ) (v : Baire → X) (e : Baire → ℕ → X)
    (hv : Continuous v) (he : Continuous e) (heRange : H ⊆ range e)
    (V : Node l → Set Baire) (U : ℕ → ∀ k : ℕ, Node k → Set Baire)
    (hV : ∀ t, IsClosed (V t)) (hU : ∀ n k t, IsClosed (U n k t))
    (hPos : ¬ StripSmall H (pointRead l v) (buffers q l v e V U)) :
    ¬ StripSmall H (pointRead (l+1) v)
      (buffers q (l+1) v e (fun z => V (trunc z)) (inheritEdgeCells U)) := by
  rintro ⟨D,hD,hCover⟩
  let G (t : Node l) := ⋃ j : ℕ, D (push t j)
  have hG (t : Node l) : MeasurableSet (G t) ∧ Small H (G t) :=
    ⟨MeasurableSet.iUnion fun j => (hD (push t j)).1,
      Small.iUnion H _ fun j => (hD (push t j)).2⟩
  let T := pointRead l v (firstLevel q l) ''
    {z ∈ buffers q l v e V U | ∀ t, pointRead l v t z ∉ G t}
  have hT := strip_positive_projection_avoiding H (pointRead l v)
    (buffers q l v e V U) hPos (firstLevel q l) G hG
  have hTa : AnalyticSet T :=
    avoided_projection_analytic q l v e V U hv he hV hU G (fun j => (hG j).1)
  have hEdge : ∃ f ∈ H, ∀ i, f i ∈ T := by
    by_contra! h
    exact hT (hReflection T hTa (fun f hf hAll => by
      obtain ⟨i,hi⟩ := h f hf; exact hi (hAll i)))
  obtain ⟨f,hf,hfT⟩ := hEdge
  obtain ⟨b, rfl⟩ := heRange hf
  choose z hz hvz using hfT
  let a (i : ℕ) := fromBuffer q l v e V U (z i) (hz i).1
  obtain ⟨b',_,hb'⟩ := successor_with_lift_bank q l v e V U b a hvz
  obtain ⟨t,ht⟩ := hCover (asBuffer q (l+1) v e _ _ b')
    (asBuffer_mem q (l+1) v e _ _ b')
  change v (b'.vertex t) ∈ D t at ht
  rw [hb' t] at ht
  apply (hz (last t)).2 (trunc t)
  refine mem_iUnion.mpr ⟨last t,?_⟩
  rw [push_last_trunc]
  exact ht

end

#print axioms avoided_projection_analytic
#print axioms positive_spreads_to_successor
end InvariantsUniversality.CompactIncompatibility.LecomteGrid


-- exact source: IULecomteFusionLimitStock

namespace InvariantsUniversality.CompactIncompatibility
open Set Function Filter
open scoped Topology


theorem shrinking_at_visible_stems {q : ℕ → Baire} {a : Baire}
    (ha : a ∈ stableDomain q) (h : ℕ → ℝ) (hAnti : Antitone h) (hNonneg : ∀ n, 0 ≤ h n)
    (hMarked : ∀ n, a ∈ PiNat.cylinder (stem q n 0) (n+1) → h (n+1) ≤ (1/2:ℝ)^n) :
    Tendsto h atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun r hr => Eventually.of_forall fun n => hr.trans_le (hNonneg n),?_⟩
  intro r hr
  have hp : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hp).2 _ hr)
  obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp ha N)
  obtain ⟨hnN,hnA⟩ := mem_iUnion.mp hn
  exact eventually_atTop.mpr ⟨n+1,fun m hm => (hAnti hm).trans_lt
    ((hMarked n hnA).trans_lt (hN n hnN))⟩

theorem shifted_shrinking_at_visible_stems {q : ℕ → Baire} {a : Baire}
    (ha : a ∈ stableDomain q) (start : ℕ) (h : ℕ → ℝ)
    (hAnti : Antitone h) (hNonneg : ∀ n, 0 ≤ h n)
    (hMarked : ∀ n, a ∈ PiNat.cylinder (stem q (start+n) 0) (start+n+1) →
      h n ≤ (1/2:ℝ)^(start+n)) :
    Tendsto h atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun r hr => Eventually.of_forall fun n => hr.trans_le (hNonneg n),?_⟩
  intro r hr
  have hp : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hp).2 _ hr)
  obtain ⟨n,hn⟩ := mem_iUnion.mp (mem_iInter.mp ha (max N start))
  obtain ⟨hnN,hnA⟩ := mem_iUnion.mp hn
  have he : start + (n-start) = n := Nat.add_sub_of_le ((le_max_right _ _).trans hnN)
  have hl := hMarked (n-start) (he.symm ▸ hnA)
  rw [he] at hl
  exact eventually_atTop.mpr ⟨n-start,fun m hm => (hAnti hm).trans_lt
    (hl.trans_lt (hN n ((le_max_left _ _).trans hnN)))⟩

theorem metric_fusion_limit {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    (S : ℕ → Set Z) (hC : ∀ n, IsClosed (S n)) (hB : ∀ n, Bornology.IsBounded (S n))
    (hN : ∀ n, (S n).Nonempty) (hAnti : Antitone S)
    (hd : Tendsto (fun n => Metric.diam (S n)) atTop (𝓝 0)) :
    ∃ x ∈ ⋂ n, S n, ∀ s : ℕ → Z, (∀ n, s n ∈ S n) → Tendsto s atTop (𝓝 x) := by
  obtain ⟨x,hx⟩ := Metric.nonempty_iInter_of_nonempty_biInter hC hB
    (fun m => ⟨(hN m).some,mem_iInter.mpr fun n => mem_iInter.mpr fun hn =>
      hAnti hn (hN m).choose_spec⟩) hd
  refine ⟨x,hx,fun s hs => ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hd).2 _ hε)
  exact ⟨N,fun n hn => (Metric.dist_le_diam_of_mem (hB n) (hs n) (mem_iInter.mp hx n)).trans_lt (hN n hn)⟩

section
variable {P : Type u} {Q : Type v} {X : Type w}
    [MetricSpace P] [CompleteSpace P] [MetricSpace Q] [CompleteSpace Q]
    [TopologicalSpace X] [T2Space X]

/-- Exact last topological step of the Lecomte construction. The hypotheses
are the closed nested vertex and edge cells of the finer complete spaces,
with shrinking only at actual marked stems, and their commuting point reads.
This neither supplies the parameter-effective positive core nor asserts that
arbitrary Borel noncolorability yields such fusion data. -/
theorem lecomte_fusion_homomorphism {q : ℕ → Baire} (A : Set (ℕ → X))
    (v : P → X) (hv : Continuous v) (e : Q → ℕ → X) (he : Continuous e)
    (hA : ∀ t, e t ∈ A)
    (V : ℕ → Baire → Set P) (U : ℕ → ℕ → Baire → Set Q)
    (vc : ∀ n z, IsClosed (V n z)) (vb : ∀ n z, Bornology.IsBounded (V n z))
    (va : ∀ z, Antitone (fun n => V n z))
    (vp : ∀ n z z', z' ∈ PiNat.cylinder z n → V n z = V n z')
    (vm : ∀ n z, z ∈ PiNat.cylinder (stem q n 0) (n+1) →
      Metric.diam (V (n+1) z) ≤ (1/2:ℝ)^n)
    (uc : ∀ n k z, IsClosed (U n k z)) (ub : ∀ n k z, Bornology.IsBounded (U n k z))
    (ua : ∀ n z, Antitone (fun k => U n k z))
    (um : ∀ n k z, branch q n 0 z ∈ PiNat.cylinder (stem q (n+k) 0) (n+k+1) →
      Metric.diam (U n k z) ≤ (1/2:ℝ)^(n+k))
    (p : ℕ → Baire → P) (q' : ℕ → ℕ → Baire → Q)
    (hp : ∀ n z, p n z ∈ V n z) (hq' : ∀ n k z, q' n k z ∈ U n k z)
    (compat : ∀ n k z i, e (q' n k z) i = v (p (n+1+k) (branch q n i z))) :
    ∃ f : stableDomain q → X, Continuous f ∧ ∀ s ∈ lecomteEdges q, f ∘ s ∈ A := by
  classical
  have vSmall (a : stableDomain q) :
      Tendsto (fun n => Metric.diam (V n a.val)) atTop (𝓝 0) :=
    shrinking_at_visible_stems a.property _ (fun n m h => Metric.diam_mono (va a.val h) (vb n a.val))
      (fun _ => Metric.diam_nonneg) (fun n hn => vm n a.val hn)
  have vEx (a : stableDomain q) := metric_fusion_limit (fun n => V n a.val)
    (fun n => vc n a.val) (fun n => vb n a.val) (fun n => ⟨p n a.val,hp n a.val⟩) (va a.val) (vSmall a)
  choose g hG hT using vEx
  have hGcont : Continuous g := by
    rw [continuous_def]
    intro B hB
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    obtain ⟨ε,hε,hB'⟩ := Metric.isOpen_iff.mp hB (g a) ha
    obtain ⟨n,hn⟩ := eventually_atTop.mp ((tendsto_order.mp (vSmall a)).2 ε hε)
    refine Filter.mem_of_superset ((PiNat.isOpen_cylinder (fun _ => ℕ) a.val n).preimage
      continuous_subtype_val |>.mem_nhds (PiNat.mem_cylinder_iff.mpr fun _ _ => rfl)) ?_
    intro b hb
    apply hB'
    apply Metric.mem_ball.mpr
    have hEq := vp n a.val b.val hb
    have hbV : g b ∈ V n a.val := hEq.symm ▸ mem_iInter.mp (hG b) n
    exact (Metric.dist_le_diam_of_mem (vb n a.val) hbV (mem_iInter.mp (hG a) n)).trans_lt (hn n le_rfl)
  refine ⟨v ∘ g,hv.comp hGcont,?_⟩
  intro s hs
  obtain ⟨n,z,hsz⟩ := hs
  have ha : branch q n 0 z ∈ stableDomain q := hsz 0 ▸ (s 0).property
  have hSmall : Tendsto (fun k => Metric.diam (U n k z)) atTop (𝓝 0) :=
    shifted_shrinking_at_visible_stems ha n _
      (fun i j hij => Metric.diam_mono (ua n z hij) (ub n i z))
      (fun _ => Metric.diam_nonneg) (um n · z)
  obtain ⟨b,_,ht⟩ := metric_fusion_limit (fun k => U n k z) (uc n · z) (ub n · z)
    (fun k => ⟨q' n k z,hq' n k z⟩) (ua n z) hSmall
  have hL := ht (fun k => q' n k z) (hq' n · z)
  have hEq : (v ∘ g) ∘ s = e b := by
    funext i
    have hRi : Tendsto (fun k => e (q' n k z) i) atTop (𝓝 (e b i)) :=
      ((continuous_apply i).comp he).continuousAt.tendsto.comp hL
    have hi := hT (s i) (fun k => p k (s i).val) (fun k => hp k (s i).val)
    have hR : Tendsto (fun k => p (n+1+k) (branch q n i z)) atTop (𝓝 (g (s i))) := by
      have hA := hi.comp (tendsto_add_atTop_nat (n+1))
      simpa only [Function.comp_def,hsz,Nat.add_comm] using hA
    have hV : Tendsto (fun k => e (q' n k z) i) atTop (𝓝 (v (g (s i)))) :=
      (hv.continuousAt.tendsto.comp hR).congr' (Eventually.of_forall fun k => (compat n k z i).symm)
    exact tendsto_nhds_unique hV hRi
  exact hEq.symm ▸ hA b

end

#print axioms lecomte_fusion_homomorphism
end InvariantsUniversality.CompactIncompatibility


-- exact source: IULecomteMarkedGridStock

namespace InvariantsUniversality.CompactIncompatibility.LecomteGrid
open Set Function MeasureTheory TopologicalSpace
open scoped Classical

noncomputable local instance : MetricSpace Baire := PiNat.metricSpaceNatNat

def marked (q : ℕ → Baire) (l : ℕ) : Node (l+1) :=
  push (firstLevel q l) 0

def zeroAt (q : ℕ → Baire) {L : ℕ} (a : EdgeAt L) : Node L :=
  castNode a.2.2.property (edgeNode (firstLevel q a.1) 0 a.2.2.val)

theorem zeroAt_injective_at_split (q : ℕ → Baire) {L : ℕ} {a b : EdgeAt L}
    (hn : a.1=b.1) (h : zeroAt q a = zeroAt q b) : a=b := by
  rcases a with ⟨n,k,t,ha⟩
  rcases b with ⟨n',k',t',hb⟩
  change n=n' at hn
  subst n'
  have hk : k=k' := by omega
  subst k'
  have ht : t=t' := by
    apply Subtype.ext
    have hval := congrArg Subtype.val h
    change ((firstLevel q n).val ++ [0]) ++ t.val =
      ((firstLevel q n).val ++ [0]) ++ t'.val at hval
    exact List.append_cancel_left hval
  subst t'
  rfl

noncomputable def markedEdge (q : ℕ → Baire) (l : ℕ) (j : Fin (l+1)) : EdgeAt (l+1) :=
  if h : ∃ a : EdgeAt (l+1), a.1=j.val ∧ zeroAt q a = marked q l then
    Classical.choose h
  else ⟨l,0,⟨[],rfl⟩,by simp⟩

theorem markedEdge_eq (q : ℕ → Baire) (l : ℕ) {a : EdgeAt (l+1)} (h : zeroAt q a = marked q l) :
    ∃ j, markedEdge q l j = a := by
  let j : Fin (l+1) := ⟨a.1,by have ha := a.2.2.property; omega⟩
  have hj : ∃ b : EdgeAt (l+1), b.1=j.val ∧ zeroAt q b = marked q l := ⟨a,rfl,h⟩
  refine ⟨j,?_⟩
  rw [markedEdge,dite_eq_left hj]
  exact zeroAt_injective_at_split q (Classical.choose_spec hj).1
    ((Classical.choose_spec hj).2.trans h.symm)

noncomputable def shrinkRadius (l : ℕ) : ℝ := (1/2:ℝ)^l / 2

noncomputable def smallBall (l : ℕ) (j : ℕ) : Set Baire :=
  Metric.closedBall (denseSeq Baire j) (shrinkRadius l)

theorem smallBall_closed (l j : ℕ) : IsClosed (smallBall l j) := Metric.isClosed_closedBall

theorem smallBall_covers (l : ℕ) (x : Baire) : ∃ j, x ∈ smallBall l j := by
  have hp : 0 < shrinkRadius l := by unfold shrinkRadius; positivity
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := (show Dense (range (denseSeq Baire)) from denseRange_denseSeq Baire).exists_mem_open
    Metric.isOpen_ball (show (Metric.ball x (shrinkRadius l)).Nonempty from ⟨x,Metric.mem_ball_self hp⟩)
  refine ⟨j,Metric.mem_closedBall.mpr ?_⟩
  rw [dist_comm x (denseSeq Baire j)]
  exact le_of_lt (Metric.mem_ball.mp hj)

theorem subset_smallBall_diam {A : Set Baire} (l j : ℕ) (h : A ⊆ smallBall l j) :
    Metric.diam A ≤ (1/2:ℝ)^l := by
  refine (Metric.diam_mono h Metric.isBounded_closedBall).trans ?_
  have hi := Metric.diam_closedBall (x := denseSeq Baire j) (r:=shrinkRadius l)
    (show 0 ≤ shrinkRadius l by unfold shrinkRadius; positivity)
  calc
    Metric.diam (smallBall l j) ≤ 2 * shrinkRadius l := hi
    _ = (1/2:ℝ)^l := by unfold shrinkRadius; ring

def MarkCode (l : ℕ) := Option (Fin (l+1)) → ℕ

noncomputable def refineV (q : ℕ → Baire) (l : ℕ) (V : Node l → Set Baire)
    (c : MarkCode l) (t : Node (l+1)) : Set Baire :=
  V (trunc t) ∩ if t=marked q l then smallBall l (c none) else univ

noncomputable def refineU (q : ℕ → Baire) (l : ℕ) (U : ℕ → ∀ k : ℕ, Node k → Set Baire)
    (c : MarkCode l) (n k : ℕ) (t : Node k) : Set Baire :=
  inheritEdgeCells U n k t ∩
    ⋂ j : Fin (l+1), ⋂ (_ : ∃ h : n+1+k=l+1, markedEdge q l j = ⟨n,k,t,h⟩),
      smallBall l (c (some j))

theorem refineV_closed (q : ℕ → Baire) (l : ℕ) (V : Node l → Set Baire)
    (hV : ∀ t, IsClosed (V t)) (c : MarkCode l) (t : Node (l+1)) :
    IsClosed (refineV q l V c t) := by
  apply (hV (trunc t)).inter
  split <;> first | exact smallBall_closed _ _ | exact isClosed_univ

theorem refineU_closed (q : ℕ → Baire) (l : ℕ) (U : ℕ → ∀ k : ℕ, Node k → Set Baire)
    (hU : ∀ n k t, IsClosed (U n k t)) (c : MarkCode l) (n k : ℕ) (t : Node k) :
    IsClosed (refineU q l U c n k t) := by
  refine IsClosed.inter ?_ (isClosed_iInter fun _ => isClosed_iInter fun _ => smallBall_closed _ _)
  cases k with
  | zero => exact isClosed_univ
  | succ k => exact hU n k (trunc t)

theorem refineV_diam (q : ℕ → Baire) (l : ℕ) (V : Node l → Set Baire) (c : MarkCode l) :
    Metric.diam (refineV q l V c (marked q l)) ≤ (1/2:ℝ)^l :=
  subset_smallBall_diam l (c none) (fun _ h => by simpa [refineV] using h.2)

theorem refineU_diam (q : ℕ → Baire) (l : ℕ) (U : ℕ → ∀ k : ℕ, Node k → Set Baire)
    (c : MarkCode l) (a : EdgeAt (l+1)) (ha : zeroAt q a = marked q l) :
    Metric.diam (refineU q l U c a.1 a.2.1 a.2.2.val) ≤ (1/2:ℝ)^l := by
  obtain ⟨j,hj⟩ := markedEdge_eq q l ha
  apply subset_smallBall_diam l (c (some j))
  intro x hx
  exact mem_iInter.mp (mem_iInter.mp hx.2 j) ⟨a.2.2.property,hj⟩

/-- Only one marked vertex and at most one marked edge per earlier split are
shrunk. All other vertex and edge certificates are carried forward. -/
theorem choose_positive_marked_refinement {X : Type u} [MeasurableSpace X]
    (H : Set (ℕ → X)) (q : ℕ → Baire) (l : ℕ) (v : Baire → X) (e : Baire → ℕ → X)
    (V : Node l → Set Baire) (U : ℕ → ∀ k : ℕ, Node k → Set Baire)
    (hp : ¬ StripSmall H (pointRead (l+1) v)
      (buffers q (l+1) v e (fun z => V (trunc z)) (inheritEdgeCells U))) :
    ∃ c : MarkCode l,
      ¬ StripSmall H (pointRead (l+1) v) (buffers q (l+1) v e (refineV q l V c) (refineU q l U c)) := by
  classical
  by_contra! h
  have : Countable (MarkCode l) := inferInstanceAs (Countable (Option (Fin (l+1)) → ℕ))
  refine hp (StripSmall.mono H (StripSmall.iUnion H _ _ h) ?_)
  intro z hz
  let read (m : Option (Fin (l+1))) : Baire :=
    match m with
    | none => z.1 (marked q l)
    | some j => z.2 (markedEdge q l j)
  choose c hc using fun m => smallBall_covers l (read m)
  refine mem_iUnion.mpr ⟨c,?_,?_⟩
  · intro t
    refine ⟨hz.1 t,?_⟩
    by_cases ht : t=marked q l
    · simpa [ht,read] using hc none
    · simpa only [ite_eq_right ht] using (mem_univ (z.1 t))
  · refine ⟨?_,hz.2.2⟩
    intro a
    refine ⟨hz.2.1 a,mem_iInter.mpr fun j => mem_iInter.mpr fun hj => ?_⟩
    obtain ⟨_,hj⟩ := hj
    simpa only [read,hj] using hc (some j)

#print axioms refineU_diam
#print axioms choose_positive_marked_refinement
end InvariantsUniversality.CompactIncompatibility.LecomteGrid


-- exact source: IULecomtePrefixSpineStock

namespace InvariantsUniversality.CompactIncompatibility.LecomteGrid
open Set Function
open scoped Classical

abbrev prefixAt (x : Baire) (n : ℕ) : Node n :=
  firstLevel (fun _ => x) n

theorem prefixAt_cylinder {x y : Baire} {n : ℕ} :
    y ∈ PiNat.cylinder x n ↔ prefixAt y n = prefixAt x n := by
  rw [PiNat.mem_cylinder_iff]
  exact ⟨fun h => Subtype.ext (congrArg List.ofFn (funext fun i : Fin n => h i i.isLt)),fun h i hi =>
    congrFun (List.ofFn_injective (congrArg Subtype.val h)) ⟨i,hi⟩⟩

theorem prefixAt_succ (x : Baire) (n : ℕ) :
    prefixAt x (n+1) = push (prefixAt x n) (x n) := by
  apply Subtype.ext
  change List.ofFn (fun i : Fin (n+1) => x i.val) = List.ofFn (fun i : Fin n => x i.val) ++ [x n]
  simpa only [List.concat_eq_append,Fin.val_castSucc,Fin.val_last] using
    (List.ofFn_succ' (fun i : Fin (n+1) => x i.val))

@[simp] theorem trunc_prefixAt (x : Baire) (n : ℕ) :
    trunc (prefixAt x (n+1)) = prefixAt x n := by
  rw [prefixAt_succ,trunc_push]

theorem prefixAt_stem_head (q : ℕ → Baire) (n i : ℕ) :
    prefixAt (stem q n i) n = firstLevel q n := by
  apply Subtype.ext
  apply congrArg List.ofFn
  funext j
  simp [stem,j.isLt]

theorem prefixAt_stem (q : ℕ → Baire) (n i : ℕ) :
    prefixAt (stem q n i) (n+1) = push (firstLevel q n) i := by
  rw [prefixAt_succ,prefixAt_stem_head]
  simp [stem]

theorem prefixAt_branch (q : ℕ → Baire) (n i k : ℕ) (z : Baire) :
    prefixAt (branch q n i z) (n+1+k) = edgeNode (firstLevel q n) i (prefixAt z k) := by
  induction k with
  | zero =>
    have he : prefixAt (branch q n i z) (n+1) = prefixAt (stem q n i) (n+1) := by
      apply prefixAt_cylinder.mp
      exact PiNat.mem_cylinder_iff.mpr fun a ha => by
        simp [branch,ha]
    change prefixAt (branch q n i z) (n+1) = _
    rw [he,prefixAt_stem]
    apply Subtype.ext
    simp [push,edgeNode,firstLevel]
  | succ k ih =>
    have h : branch q n i z (n+1+k) = z k := by
      rw [branch,ite_eq_right (by omega)]
      congr 1
      omega
    calc
      prefixAt (branch q n i z) (n+1+(k+1)) =
          push (prefixAt (branch q n i z) (n+1+k)) (branch q n i z (n+1+k)) :=
        prefixAt_succ _ _
      _ = push (edgeNode (firstLevel q n) i (prefixAt z k)) (z k) := by rw [ih,h]
      _ = edgeNode (firstLevel q n) i (prefixAt z (k+1)) := by
        rw [prefixAt_succ]
        apply Subtype.ext
        simp [edgeNode,push,List.append_assoc]

theorem prefixAt_mark {q : ℕ → Baire} {n : ℕ} {z : Baire}
    (h : z ∈ PiNat.cylinder (stem q n 0) (n+1)) :
    prefixAt z (n+1) = marked q n :=
  (prefixAt_cylinder.mp h).trans (prefixAt_stem _ _ _)

#print axioms prefixAt_branch
end InvariantsUniversality.CompactIncompatibility.LecomteGrid


-- exact source: IULecomtePositiveChainStock

namespace InvariantsUniversality.CompactIncompatibility.LecomteGrid
open Set Function MeasureTheory TopologicalSpace
open scoped Classical

noncomputable local instance : MetricSpace Baire := PiNat.metricSpaceNatNat
noncomputable local instance : Bornology Baire := PiNat.metricSpaceNatNat.toPseudoMetricSpace.toBornology
local instance : BoundedSpace Baire := Metric.boundedSpace_iff.mpr ⟨1,fun a b => PiNat.dist_le_one a b⟩

section
variable {X : Type u} [MeasurableSpace X] (H : Set (ℕ → X))
    (q : ℕ → Baire) (v : Baire → X) (e : Baire → ℕ → X)

structure Stage (l : ℕ) where
  V : Node l → Set Baire
  U : ℕ → ∀ k : ℕ, Node k → Set Baire
  vc : ∀ t, IsClosed (V t)
  uc : ∀ n k t, IsClosed (U n k t)
  positive : ¬ StripSmall H (pointRead l v) (buffers q l v e V U)

theorem node_zero_unique (a b : Node 0) : a=b := by
  apply Subtype.ext
  rw [List.length_eq_zero_iff.mp a.property,List.length_eq_zero_iff.mp b.property]

def baseStage (hv : Surjective v) (hH : ¬ BorelColorable H) : Stage H q v e 0 := by
  refine ⟨fun _ => univ,fun _ _ _ => univ,fun _ => isClosed_univ,fun _ _ _ => isClosed_univ,?_⟩
  rintro ⟨D,hD,h⟩
  apply hH
  apply (small_univ_iff_colorable H).mp
  apply Small.mono H (hD (firstLevel q 0)).2
  intro x _
  obtain ⟨p,rfl⟩ := hv x
  let z : Buffer 0 := ⟨fun _ => p,fun _ _ => 0⟩
  have hz : z ∈ buffers q 0 v e (fun _ => univ) (fun _ _ _ => univ) := by
    refine ⟨fun _ => trivial,fun _ => trivial,?_⟩
    intro a
    have ha := a.2.2.property
    omega
  obtain ⟨i,hi⟩ := h z hz
  rw [node_zero_unique i (firstLevel q 0)] at hi
  exact hi

theorem Stage.hasBuffer {l : ℕ} (S : Stage H q v e l) :
    (buffers q l v e S.V S.U).Nonempty := by
  by_contra! h
  apply S.positive
  refine ⟨fun _ => ∅,fun _ => ⟨MeasurableSet.empty,Small.empty H⟩,?_⟩
  exact fun z hz => False.elim (by rw [h] at hz; exact hz)

variable [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [BorelSpace X]
    (hReflection : ∀ B : Set X, AnalyticSet B → Independent H B → Small H B)
    (hv : Continuous v) (he : Continuous e) (heRange : H ⊆ range e)

noncomputable def Stage.plan {l : ℕ} (S : Stage H q v e l) :
    {c : MarkCode l // ¬ StripSmall H (pointRead (l+1) v)
      (buffers q (l+1) v e (refineV q l S.V c) (refineU q l S.U c))} :=
  let h := choose_positive_marked_refinement H q l v e S.V S.U
    (positive_spreads_to_successor H hReflection q l v e hv he heRange S.V S.U S.vc S.uc S.positive)
  ⟨Classical.choose h,Classical.choose_spec h⟩

noncomputable def Stage.next {l : ℕ} (S : Stage H q v e l) : Stage H q v e (l+1) :=
  let c := S.plan H q v e hReflection hv he heRange
  ⟨refineV q l S.V c.val,refineU q l S.U c.val,refineV_closed q l S.V S.vc c.val,
    refineU_closed q l S.U S.uc c.val,c.property⟩

noncomputable def stageChain (hvS : Surjective v) (hH : ¬ BorelColorable H) (l : ℕ) :
    Stage H q v e l := match l with
  | 0 => baseStage H q v e hvS hH
  | l+1 => (stageChain hvS hH l).next H q v e hReflection hv he heRange

include hReflection hv he in
/-- The full continuous obstruction from closed analytic witnesses and Borel
hulls of analytic independent sets. The assembled grid genuinely stays
strip-positive, and no noncolorability-to-fusion interface is assumed. -/
theorem positive_grid_yields_homomorphism (hvS : Surjective v) (heExact : range e = H)
    (hH : ¬ BorelColorable H) :
    ∃ f : stableDomain q → X, Continuous f ∧ ∀ s ∈ lecomteEdges q, f ∘ s ∈ H := by
  classical
  let heRange : H ⊆ range e := heExact.ge
  let S := stageChain H q v e hReflection hv he heRange hvS hH
  let b (l : ℕ) : Buffer l := Classical.choose ((S l).hasBuffer H q v e)
  have hb (l : ℕ) : b l ∈ buffers q l v e (S l).V (S l).U :=
    Classical.choose_spec ((S l).hasBuffer H q v e)
  let V (n : ℕ) (z : Baire) := (S n).V (prefixAt z n)
  let U (n k : ℕ) (z : Baire) := (S (n+1+k)).U n k (prefixAt z k)
  let p (n : ℕ) (z : Baire) := (b n).1 (prefixAt z n)
  let r (n k : ℕ) (z : Baire) := (b (n+1+k)).2 ⟨n,k,prefixAt z k,rfl⟩
  have hVAnti (z : Baire) : Antitone (fun n => V n z) := by
    apply antitone_nat_of_succ_le
    intro n a ha
    change a ∈ (S n).V (prefixAt z n)
    have hOld : a ∈ (S n).V (trunc (prefixAt z (n+1))) := ha.1
    simpa only [trunc_prefixAt] using hOld
  have hUAnti (n : ℕ) (z : Baire) : Antitone (fun k => U n k z) := by
    apply antitone_nat_of_succ_le
    intro k a ha
    change a ∈ (S (n+1+k)).U n k (prefixAt z k)
    have hOld : a ∈ (S (n+1+k)).U n k (trunc (prefixAt z (k+1))) := ha.1
    simpa only [trunc_prefixAt] using hOld
  have hVM : ∀ n z, z ∈ PiNat.cylinder (stem q n 0) (n+1) →
      Metric.diam (V (n+1) z) ≤ (1/2:ℝ)^n := by
    intro n z hz
    change Metric.diam (refineV q n (S n).V ((S n).plan H q v e hReflection hv he heRange).val
      (prefixAt z (n+1))) ≤ (1/2:ℝ)^n
    rw [prefixAt_mark hz]
    exact refineV_diam _ _ _ _
  have hUM : ∀ n k z, branch q n 0 z ∈ PiNat.cylinder (stem q (n+k) 0) (n+k+1) →
      Metric.diam (U n k z) ≤ (1/2:ℝ)^(n+k) := by
    intro n k z hz
    have hnk : n+1+k=n+k+1 := by omega
    let a : EdgeAt (n+k+1) := ⟨n,k,prefixAt z k,hnk⟩
    have hz0 : zeroAt q a = marked q (n+k) := by
      have hVal := congrArg Subtype.val (prefixAt_mark hz)
      have hB := congrArg Subtype.val (prefixAt_branch q n 0 k z)
      apply Subtype.ext
      exact hB.symm.trans (by rwa [hnk])
    have hD := refineU_diam q (n+k) (S (n+k)).U
      ((S (n+k)).plan H q v e hReflection hv he heRange).val a hz0
    change Metric.diam ((S (n+k+1)).U n k (prefixAt z k)) ≤ (1/2:ℝ)^(n+k) at hD
    unfold U
    rwa [hnk]
  have hCompat : ∀ n k z i, e (r n k z) i = v (p (n+1+k) (branch q n i z)) := by
    intro n k z i
    have hr := congrFun ((hb (n+1+k)).2.2 ⟨n,k,prefixAt z k,rfl⟩) i
    change e (r n k z) i = v ((b (n+1+k)).1
      (edgeNode (firstLevel q n) i (prefixAt z k))) at hr
    simpa only [p,prefixAt_branch] using hr
  exact lecomte_fusion_homomorphism H v hv e he (fun t => heExact ▸ mem_range_self t) V U
    (fun n z => (S n).vc _) (fun _ _ => Bornology.IsBounded.all _) hVAnti
    (fun n z z' h => congrArg (S n).V (prefixAt_cylinder.mp h).symm) hVM
    (fun n k _ => (S (n+1+k)).uc n k _) (fun _ _ _ => Bornology.IsBounded.all _) hUAnti hUM
    p r (fun n z => (hb n).1 (prefixAt z n)) (fun n k z => (hb (n+1+k)).2.1
      ⟨n,k,prefixAt z k,rfl⟩) hCompat

end

#print axioms positive_grid_yields_homomorphism
end InvariantsUniversality.CompactIncompatibility.LecomteGrid


-- exact source: IULecomteClosedCarrierFusionStock

namespace InvariantsUniversality.CompactIncompatibility
open Set Function

/-- Reuse the exact limit theorem on the closed subtype of actual
edge witnesses. The unrestricted edge reader need not take values
in the hypergraph. -/
theorem lecomte_closed_carrier_fusion {q : ℕ → Baire}
    {P : Type u} {Q : Type v} {X : Type w}
    [MetricSpace P] [CompleteSpace P] [MetricSpace Q] [CompleteSpace Q]
    [TopologicalSpace X] [T2Space X] (A : Set (ℕ → X))
    (v : P → X) (hv : Continuous v) (e : Q → ℕ → X) (he : Continuous e)
    (D : Set Q) (hD : IsClosed D) (hA : ∀ t ∈ D, e t ∈ A)
    (V : ℕ → Baire → Set P) (U : ℕ → ℕ → Baire → Set Q)
    (vc : ∀ n z, IsClosed (V n z)) (vb : ∀ n z, Bornology.IsBounded (V n z))
    (va : ∀ z, Antitone (fun n => V n z))
    (vp : ∀ n z z', z' ∈ PiNat.cylinder z n → V n z = V n z')
    (vm : ∀ n z, z ∈ PiNat.cylinder (stem q n 0) (n+1) →
      Metric.diam (V (n+1) z) ≤ (1/2:ℝ)^n)
    (uc : ∀ n k z, IsClosed (U n k z)) (ub : ∀ n k z, Bornology.IsBounded (U n k z))
    (ua : ∀ n z, Antitone (fun k => U n k z))
    (um : ∀ n k z, branch q n 0 z ∈ PiNat.cylinder (stem q (n+k) 0) (n+k+1) →
      Metric.diam (U n k z) ≤ (1/2:ℝ)^(n+k))
    (p : ℕ → Baire → P) (r : ℕ → ℕ → Baire → Q)
    (hp : ∀ n z, p n z ∈ V n z) (hr : ∀ n k z, r n k z ∈ U n k z)
    (hrD : ∀ n k z, r n k z ∈ D)
    (compat : ∀ n k z i, e (r n k z) i = v (p (n+1+k) (branch q n i z))) :
    ∃ f : stableDomain q → X, Continuous f ∧ ∀ s ∈ lecomteEdges q, f ∘ s ∈ A := by
  let : CompleteSpace D := hD.isComplete.completeSpace_coe
  let U' (n k : ℕ) (z : Baire) : Set D := Subtype.val ⁻¹' U n k z
  let r' (n k : ℕ) (z : Baire) : D := ⟨r n k z,hrD n k z⟩
  have hIso : Isometry (Subtype.val : D → Q) := isometry_subtype_coe
  have hdiam (n k : ℕ) (z : Baire) : Metric.diam (U' n k z)≤Metric.diam (U n k z) := by
    rw [← hIso.diam_image]
    exact Metric.diam_mono (image_preimage_subset _ _) (ub n k z)
  exact lecomte_fusion_homomorphism A v hv (e ∘ Subtype.val) (he.comp continuous_subtype_val)
    (fun t => hA t.val t.property) V U' vc vb va vp vm
    (fun n k z => (uc n k z).preimage continuous_subtype_val)
    (fun n k z => hIso.antilipschitzWith.isBounded_preimage (ub n k z))
    (fun n z _ _ h => preimage_mono (ua n z h))
    (fun n k z h => (hdiam n k z).trans (um n k z h))
    p r' hp hr compat

#print axioms lecomte_closed_carrier_fusion
end InvariantsUniversality.CompactIncompatibility


-- exact source: IULecomteReplayGridStock

namespace InvariantsUniversality.CompactIncompatibility.LecomteGrid
open Set Function MeasureTheory TopologicalSpace
open scoped Classical

noncomputable local instance : MetricSpace Baire := PiNat.metricSpaceNatNat
noncomputable local instance : Bornology Baire := PiNat.metricSpaceNatNat.toPseudoMetricSpace.toBornology
local instance : BoundedSpace Baire := Metric.boundedSpace_iff.mpr ⟨1,fun a b => PiNat.dist_le_one a b⟩

abbrev ReplayCode := (l : ℕ) → Option (Fin (l+1)) → ℕ

noncomputable def replayV (q : ℕ→Baire) (c : ReplayCode) : (l : ℕ) → Node l → Set Baire
  | 0 => fun _ => univ
  | l+1 => refineV q l (replayV q c l) (c l)

noncomputable def replayU (q : ℕ→Baire) (c : ReplayCode) :
    ℕ → ℕ → (k : ℕ) → Node k → Set Baire
  | 0 => fun _ _ _ => univ
  | l+1 => refineU q l (replayU q c l) (c l)

theorem replayV_closed (q : ℕ→Baire) (c : ReplayCode) (l : ℕ) (t : Node l) :
    IsClosed (replayV q c l t) := by
  induction l with
  | zero => exact isClosed_univ
  | succ l ih => exact refineV_closed q l _ ih _ t

theorem replayU_closed (q : ℕ→Baire) (c : ReplayCode) (l n k : ℕ) (t : Node k) :
    IsClosed (replayU q c l n k t) := by
  induction l generalizing n k with
  | zero => exact isClosed_univ
  | succ l ih => exact refineU_closed q l _ ih _ n k t

variable {X : Type u}

def ReplayGrid (q : ℕ→Baire) (v : Baire→X) (e : Baire→ℕ→X) (D : Set Baire)
    (c : ReplayCode) (b : (l : ℕ) → Buffer l) : Prop :=
  ∀ l, b l ∈ buffers q l v e (replayV q c l) (replayU q c l) ∧ ∀ a, (b l).2 a ∈ D


/-- The certificate uses only membership, refinement, and one bank
of actual edge points at each stage, not any assertion of positivity. -/
theorem ReplayGrid.homomorphism [TopologicalSpace X] [T2Space X] {H : Set (ℕ→X)}
    {q : ℕ→Baire} {v : Baire→X} {e : Baire→ℕ→X} {D : Set Baire}
    (hv : Continuous v) (he : Continuous e) (hd : IsClosed D)
    (hD : ∀ x∈D, e x∈H) {c : ReplayCode} {b : (l:ℕ)→Buffer l}
    (h : ReplayGrid q v e D c b) :
    ∃ f : stableDomain q → X, Continuous f ∧ ∀ s ∈ lecomteEdges q, f ∘ s ∈ H := by
  have hb (l : ℕ) : b l ∈ buffers q l v e (replayV q c l) (replayU q c l) := (h l).1
  let V (n : ℕ) (z : Baire) := replayV q c n (prefixAt z n)
  let U (n k : ℕ) (z : Baire) := replayU q c (n+1+k) n k (prefixAt z k)
  let p (n : ℕ) (z : Baire) := (b n).1 (prefixAt z n)
  let r (n k : ℕ) (z : Baire) := (b (n+1+k)).2 ⟨n,k,prefixAt z k,rfl⟩
  have hVAnti (z : Baire) : Antitone (fun n => V n z) := by
    apply antitone_nat_of_succ_le
    intro n a ha
    change a ∈ replayV q c n (prefixAt z n)
    have hOld : a ∈ replayV q c n (trunc (prefixAt z (n+1))) := ha.1
    simpa only [trunc_prefixAt] using hOld
  have hUAnti (n : ℕ) (z : Baire) : Antitone (fun k => U n k z) := by
    apply antitone_nat_of_succ_le
    intro k a ha
    change a ∈ replayU q c (n+1+k) n k (prefixAt z k)
    have hOld : a ∈ replayU q c (n+1+k) n k (trunc (prefixAt z (k+1))) := ha.1
    simpa only [trunc_prefixAt] using hOld
  have hVM : ∀ n z, z ∈ PiNat.cylinder (stem q n 0) (n+1) →
      Metric.diam (V (n+1) z) ≤ (1/2:ℝ)^n := by
    intro n z hz
    change Metric.diam (refineV q n (replayV q c n) (c n)
      (prefixAt z (n+1))) ≤ (1/2:ℝ)^n
    rw [prefixAt_mark hz]
    exact refineV_diam _ _ _ _
  have hUM : ∀ n k z, branch q n 0 z ∈ PiNat.cylinder (stem q (n+k) 0) (n+k+1) →
      Metric.diam (U n k z) ≤ (1/2:ℝ)^(n+k) := by
    intro n k z hz
    have hnk : n+1+k=n+k+1 := by omega
    let a : EdgeAt (n+k+1) := ⟨n,k,prefixAt z k,hnk⟩
    have hz0 : zeroAt q a = marked q (n+k) := by
      have hVal := congrArg Subtype.val (prefixAt_mark hz)
      have hB := congrArg Subtype.val (prefixAt_branch q n 0 k z)
      apply Subtype.ext
      exact hB.symm.trans (by rwa [hnk])
    have hD := refineU_diam q (n+k) (replayU q c (n+k))
      (c (n+k)) a hz0
    change Metric.diam (replayU q c (n+k+1) n k (prefixAt z k)) ≤ (1/2:ℝ)^(n+k) at hD
    unfold U
    rwa [hnk]
  have hCompat : ∀ n k z i, e (r n k z) i = v (p (n+1+k) (branch q n i z)) := by
    intro n k z i
    have hr := congrFun ((hb (n+1+k)).2.2 ⟨n,k,prefixAt z k,rfl⟩) i
    change e (r n k z) i = v ((b (n+1+k)).1
      (edgeNode (firstLevel q n) i (prefixAt z k))) at hr
    simpa only [p,prefixAt_branch] using hr
  exact lecomte_closed_carrier_fusion H v hv e he D hd hD V U
    (fun n z => replayV_closed q c n _) (fun _ _ => Bornology.IsBounded.all _) hVAnti
    (fun n z z' h => congrArg (replayV q c n) (prefixAt_cylinder.mp h).symm) hVM
    (fun n k _ => replayU_closed q c (n+1+k) n k _) (fun _ _ _ => Bornology.IsBounded.all _) hUAnti hUM
    p r (fun n z => (hb n).1 (prefixAt z n)) (fun n k z => (hb (n+1+k)).2.1
      ⟨n,k,prefixAt z k,rfl⟩) (fun n k z => (h (n+1+k)).2 _) hCompat

/-- Positive grids give the plain countable certificate. Marked balls
and buffer occupants are exported, while strip-positivity is used
only to obtain them. -/
theorem exists_replayGrid_of_not_colorable
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (H : Set (ℕ→X)) (q : ℕ→Baire)
    (v : Baire→X) (e : Baire→ℕ→X)
    (hReflection : ∀ B : Set X, AnalyticSet B → Independent H B → Small H B)
    (hv : Continuous v) (he : Continuous e) (hvS : Surjective v) (heExact : range e=H)
    (hH : ¬ BorelColorable H) :
    ∃ c : ReplayCode, ∃ b : (l:ℕ)→Buffer l, ReplayGrid q v e univ c b := by
  let heRange : H ⊆ range e := heExact.ge
  let S := stageChain H q v e hReflection hv he heRange hvS hH
  let c : ReplayCode := fun l => ((S l).plan H q v e hReflection hv he heRange).val
  let b (l : ℕ) : Buffer l := ((S l).hasBuffer H q v e).some
  have hV (l : ℕ) : replayV q c l=(S l).V := by
    induction l with
    | zero => rfl
    | succ l ih =>
      change refineV q l (replayV q c l) (c l) = refineV q l (S l).V (c l)
      rw [ih]
  have hU (l : ℕ) : replayU q c l=(S l).U := by
    induction l with
    | zero => rfl
    | succ l ih =>
      change refineU q l (replayU q c l) (c l) = refineU q l (S l).U (c l)
      rw [ih]
  refine ⟨c,b,fun l => ⟨?_,fun _ => trivial⟩⟩
  rw [hV,hU]
  exact ((S l).hasBuffer H q v e).choose_spec

#print axioms ReplayGrid.homomorphism
#print axioms exists_replayGrid_of_not_colorable
end InvariantsUniversality.CompactIncompatibility.LecomteGrid

-- exact source: IUCompactConflictSynchronousReaderStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.Synchronous
open Set Function TopologicalSpace MeasureTheory
open scoped Classical Topology

local instance : TopologicalSpace (List ℕ) := ⊥
local instance : DiscreteTopology (List ℕ) := ⟨rfl⟩

/-- A countable raw table determines a total continuous map, with
a uniform finite dependency for each coordinate. No continuity codes
with a separate pathwise totality test are needed. -/
def syncRead (r : List ℕ→ℕ) (x : Baire) : Baire :=
  fun i => r (prefixOf x (i+1))

theorem prefixOf_continuous (n : ℕ) : Continuous (fun x : Baire => prefixOf x n) := by
  let f : (Fin n → ℕ) → List ℕ := List.ofFn
  have h : Continuous (fun x : Baire => fun i : Fin n => x i) :=
    continuous_pi fun i => continuous_apply i.val
  exact (continuous_of_discreteTopology (f:=f)).comp h

theorem syncRead_continuous :
    Continuous (fun a : (List ℕ→ℕ)×Baire => syncRead a.1 a.2) := by
  apply continuous_pi
  intro i
  let p (a : (List ℕ→ℕ)×Baire) : List ℕ := prefixOf a.2 (i+1)
  have hp : Continuous p := (prefixOf_continuous _).comp continuous_snd
  apply continuous_iff_continuousAt.mpr
  intro a
  have hOpen : IsOpen ({p a} : Set (List ℕ)) := isOpen_discrete _
  have hN : {p a} ∈ 𝓝 (p a) := hOpen.mem_nhds (mem_singleton _)
  have he : ∀ᶠ b in 𝓝 a, p b=p a := continuousAt_def.mp hp.continuousAt _ hN
  apply ContinuousAt.congr
    ((continuous_apply (p a)).comp continuous_fst).continuousAt
  exact he.mono fun b hb => by
    change b.1 (p a) = b.1 (p b)
    exact congrArg b.1 hb.symm

def GoodWord (D : Set Baire) (w : List ℕ) : Prop :=
  ∃ z ∈ D, realizes w z

noncomputable def correctedDigit (D : Set Baire) (w : List ℕ) (i : ℕ) : ℕ :=
  if GoodWord D (w++[i]) then i
  else if h : ∃ j, GoodWord D (w++[j]) then Nat.find h else 0

theorem GoodWord.extend {D : Set Baire} {w : List ℕ} (h : GoodWord D w) :
    ∃ j, GoodWord D (w++[j]) := by
  obtain ⟨z,hz,hw⟩ := h
  refine ⟨z w.length,z,hz,?_⟩
  intro i hi
  by_cases h' : i<w.length
  · rw [List.getElem?_append_left h']
    exact hw _ h'
  · have hEq : i=w.length := by simp only [List.length_append,List.length_singleton] at hi; omega
    subst i
    rw [List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl

theorem correctedDigit_good {D : Set Baire} {w : List ℕ} (h : GoodWord D w) (i : ℕ) :
    GoodWord D (w++[correctedDigit D w i]) := by
  by_cases H : GoodWord D (w++[i])
  · rwa [correctedDigit,ite_eq_left H]
  · rw [correctedDigit,ite_eq_right H,dite_eq_left h.extend]
    exact Nat.find_spec h.extend

noncomputable def outWord (D : Set Baire) (u : List ℕ) : List ℕ :=
  u.foldl (fun w i => w ++ [correctedDigit D w i]) []

theorem prefix_outWord_succ (D : Set Baire) (x : Baire) (n : ℕ) :
    outWord D (prefixOf x (n+1)) =
      outWord D (prefixOf x n) ++ [correctedDigit D (outWord D (prefixOf x n)) (x n)] := by
  rw [PairedSeparator.prefixOf_succ]
  simp [outWord,List.foldl_append]

noncomputable def retractTable (D : Set Baire) (u : List ℕ) : ℕ :=
  (outWord D u).getLastD 0

theorem prefix_syncRead_retractTable (D : Set Baire) (x : Baire) (n : ℕ) :
    prefixOf (syncRead (retractTable D) x) n = outWord D (prefixOf x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PairedSeparator.prefixOf_succ,ih,prefix_outWord_succ]
    simp [syncRead,retractTable,prefix_outWord_succ]

theorem GoodWord.prefix_closed_carrier {D : Set Baire} (hD : IsClosed D)
    (x : Baire) (h : ∀ n, GoodWord D (prefixOf x n)) : x∈D := by
  by_contra hx
  obtain ⟨V,hV,hxV,hSub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open hx hD.isOpen_compl
  obtain ⟨u,n,rfl⟩ := hV
  obtain ⟨z,hz,hWord⟩ := h n
  have hZ : z∈PiNat.cylinder u n :=
    PiNat.mem_cylinder_iff.mpr (fun i hi =>
      ((realizes_prefix x z n).mp hWord i hi).trans ((PiNat.mem_cylinder_iff.mp hxV) i hi))
  exact hSub hZ hz

theorem syncRead_retractTable_mem {D : Set Baire} (hD : IsClosed D) (hN : D.Nonempty) (x : Baire) :
    syncRead (retractTable D) x ∈ D := by
  apply GoodWord.prefix_closed_carrier hD
  intro n
  rw [prefix_syncRead_retractTable]
  induction n with
  | zero => obtain ⟨z,hz⟩ := hN; exact ⟨z,hz,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    rw [prefix_outWord_succ]
    exact correctedDigit_good ih (x n)

theorem syncRead_retractTable_fixed {D : Set Baire} {x : Baire} (hx : x∈D) :
    syncRead (retractTable D) x = x := by
  have h (n : ℕ) : outWord D (prefixOf x n) = prefixOf x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have H : GoodWord D (prefixOf x (n+1)) :=
        ⟨x,hx,(realizes_prefix x x (n+1)).mpr fun _ _ => rfl⟩
      rw [PairedSeparator.prefixOf_succ] at H
      rw [prefix_outWord_succ,ih,correctedDigit,ite_eq_left H,PairedSeparator.prefixOf_succ]
  funext i
  change (outWord D (prefixOf x (i+1))).getLastD 0 = x i
  rw [h,PairedSeparator.prefixOf_succ]
  simp

theorem closed_nonempty_has_syncReader {D : Set Baire} (hD : IsClosed D) (hN : D.Nonempty) :
    ∃ r : List ℕ→ℕ, range (syncRead r) = D := by
  refine ⟨retractTable D,subset_antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact syncRead_retractTable_mem hD hN x
  · intro x hx
    exact ⟨x,syncRead_retractTable_fixed hx⟩

#print axioms syncRead_continuous
#print axioms closed_nonempty_has_syncReader
end InvariantsUniversality.CompactIncompatibility.TreeLower.Synchronous

-- exact source: IULecomteReplayGridBorelStock

namespace InvariantsUniversality.CompactIncompatibility.LecomteGrid
open Set Function MeasureTheory TopologicalSpace
open scoped Classical

noncomputable local instance : MetricSpace Baire := PiNat.metricSpaceNatNat

theorem read_forall_borel {W : Type*} [MeasurableSpace W] {ι : Type*} [Countable ι]
    (P : ι→W→Prop) (h : ∀ i, MeasurableSet {w | P i w}) :
    MeasurableSet {w | ∀ i, P i w} := by
  rw [show {w | ∀ i, P i w} = ⋂ i, {w | P i w} by ext w; simp]
  exact MeasurableSet.iInter h

theorem smallBall_membership_borel {W : Type*} [MeasurableSpace W] (l : ℕ)
    {x : W→Baire} {c : W→ℕ} (hx : Measurable x) (hc : Measurable c) :
    MeasurableSet {w | x w∈smallBall l (c w)} := by
  rw [show {w | x w∈smallBall l (c w)} =
    ⋃ n : ℕ, {w | c w=n} ∩ x ⁻¹' smallBall l n by
      ext w
      simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_preimage]
      exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩]
  exact MeasurableSet.iUnion fun n => (hc (measurableSet_singleton n)).inter
    (hx (smallBall_closed l n).measurableSet)

theorem replayV_membership_borel {W : Type*} [MeasurableSpace W] (q : ℕ→Baire)
    {c : W→ReplayCode} (hc : ∀ l j, Measurable (fun w => c w l j))
    {x : W→Baire} (hx : Measurable x) (l : ℕ) (t : Node l) :
    MeasurableSet {w | x w∈replayV q (c w) l t} := by
  induction l with
  | zero => simp [replayV]
  | succ l ih =>
    by_cases ht : t=marked q l
    · rw [show {w | x w ∈ replayV q (c w) (l+1) t} =
          {w | x w∈replayV q (c w) l (trunc t)} ∩ {w | x w∈smallBall l (c w l none)} by
            ext w; simp only [replayV,refineV,ite_eq_left ht,mem_inter_iff,mem_ofPred_eq]]
      exact (ih (trunc t)).inter (smallBall_membership_borel l hx (hc l none))
    · simpa only [replayV,refineV,ite_eq_right ht,inter_univ] using ih (trunc t)

theorem replayU_membership_borel {W : Type*} [MeasurableSpace W] (q : ℕ→Baire)
    {c : W→ReplayCode} (hc : ∀ l j, Measurable (fun w => c w l j))
    {x : W→Baire} (hx : Measurable x) (l n k : ℕ) (t : Node k) :
    MeasurableSet {w | x w∈replayU q (c w) l n k t} := by
  induction l generalizing n k with
  | zero => simp [replayU]
  | succ l ih =>
    have hInherit : MeasurableSet
        {w | x w∈inheritEdgeCells (replayU q (c w) l) n k t} := by
      cases k with
      | zero => simp [inheritEdgeCells]
      | succ k => exact ih n k (trunc t)
    have hBall : MeasurableSet {w | ∀ j : Fin (l+1),
        ∀ _ : ∃ h : n+1+k=l+1, markedEdge q l j = ⟨n,k,t,h⟩,
          x w∈smallBall l (c w l (some j))} :=
      read_forall_borel _ (fun j => by
        by_cases h : ∃ e : n+1+k=l+1, markedEdge q l j = ⟨n,k,t,e⟩
        · simpa only [h,true_implies] using smallBall_membership_borel l hx (hc l (some j))
        · simp [h])
    rw [show {w | x w∈replayU q (c w) (l+1) n k t} =
        {w | x w∈inheritEdgeCells (replayU q (c w) l) n k t} ∩
        {w | ∀ j : Fin (l+1),
          ∀ _ : ∃ h : n+1+k=l+1, markedEdge q l j = ⟨n,k,t,h⟩,
            x w∈smallBall l (c w l (some j))} by
              ext w; simp only [replayU,refineU,mem_inter_iff,mem_iInter,mem_ofPred_eq]]
    exact hInherit.inter hBall

/-- Fixed Cartesian code: synchronous edge decoder, marks, and buffers.
All coordinate index sets are countable. -/
abbrev CertificateTape := (List ℕ→ℕ) × ReplayCode × ((l : ℕ)→Buffer l)

abbrev CertificateDigit :=
  List ℕ ⊕ ((Σ l : ℕ, Option (Fin (l+1))) ⊕
    ((Σ l : ℕ, Node l×ℕ) ⊕ (Σ l : ℕ, EdgeAt l×ℕ)))

/-- Literally flatten all countably many dependent positions to one
real; surjectivity is exact, not almost-everywhere coding. -/
theorem certificateTape_measurable_decode :
    ∃ d : Baire→CertificateTape, Measurable d ∧ Surjective d := by
  obtain ⟨code,hCode⟩ := exists_injective_nat CertificateDigit
  let d (x : Baire) : CertificateTape :=
    (fun t => x (code (.inl t)),
      fun l j => x (code (.inr (.inl ⟨l,j⟩))),
      fun l => (fun t i => x (code (.inr (.inr (.inl ⟨l,t,i⟩)))),
        fun a i => x (code (.inr (.inr (.inr ⟨l,a,i⟩))))))
  refine ⟨d,?_ ,?_⟩
  · exact (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
      ((Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
        (Measurable.of_eval fun _ =>
          (Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
            (Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _)))
  · intro R
    let read : CertificateDigit → ℕ
      | .inl t => R.1 t
      | .inr (.inl ⟨l,j⟩) => R.2.1 l j
      | .inr (.inr (.inl ⟨l,t,i⟩)) => (R.2.2 l).1 t i
      | .inr (.inr (.inr ⟨l,a,i⟩)) => (R.2.2 l).2 a i
    let : Nonempty CertificateDigit := ⟨.inl []⟩
    refine ⟨read ∘ invFun code, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · funext t
      change read (invFun code (code (.inl t)))=R.1 t
      rw [leftInverse_invFun hCode]
    · funext l j
      change read (invFun code (code (.inr (.inl ⟨l,j⟩))))=R.2.1 l j
      rw [leftInverse_invFun hCode]
    · funext l
      apply Prod.ext
      · funext t i
        change read (invFun code (code (.inr (.inr (.inl ⟨l,t,i⟩)))))=(R.2.2 l).1 t i
        rw [leftInverse_invFun hCode]
      · funext a i
        change read (invFun code (code (.inr (.inr (.inr ⟨l,a,i⟩)))))=(R.2.2 l).2 a i
        rw [leftInverse_invFun hCode]

variable {P : Type u} [TopologicalSpace P] [SecondCountableTopology P] [T2Space P] [MeasurableSpace P] [BorelSpace P]

def ReadReplay (q : ℕ→Baire) (e : Baire→P×(ℕ→Baire)) (p : P)
    (R : CertificateTape) : Prop :=
  let read := e ∘ TreeLower.Synchronous.syncRead R.1
  ReplayGrid q id (Prod.snd ∘ read) {b | (read b).1=p} R.2.1 R.2.2

theorem readReplay_borel (q : ℕ→Baire) {e : Baire→P×(ℕ→Baire)} (he : Continuous e) :
    MeasurableSet {w : P×CertificateTape | ReadReplay q e w.1 w.2} := by
  let W := P×CertificateTape
  let c (w : W) : ReplayCode := w.2.2.1
  let b (w : W) (l : ℕ) : Buffer l := w.2.2.2 l
  let read (w : W) (a : Baire) : P×(ℕ→Baire) := e (TreeLower.Synchronous.syncRead w.2.1 a)
  have hC (l j) : Measurable (fun w : W => c w l j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply l).comp measurable_snd.snd.fst)
  have hB (l) : Measurable (fun w : W => b w l) :=
    (measurable_pi_apply l).comp measurable_snd.snd.snd
  have hX (l) (t : Node l) : Measurable (fun w : W => (b w l).1 t) :=
    (measurable_pi_apply t).comp (hB l).fst
  have hZ (l) (a : EdgeAt l) : Measurable (fun w : W => (b w l).2 a) :=
    (measurable_pi_apply a).comp (hB l).snd
  have hRead (l) (a : EdgeAt l) : Measurable (fun w : W => read w ((b w l).2 a)) :=
    he.measurable.comp (TreeLower.Synchronous.syncRead_continuous.measurable.comp
      (measurable_snd.fst.prodMk (hZ l a)))
  apply read_forall_borel
  intro l
  have hVm : MeasurableSet {w : W | ∀ t : Node l, (b w l).1 t ∈ replayV q (c w) l t} :=
    read_forall_borel _ (fun t => replayV_membership_borel q hC (hX l t) l t)
  have hUm : MeasurableSet {w : W | ∀ a : EdgeAt l,
      (b w l).2 a ∈ replayU q (c w) l a.1 a.2.1 a.2.2.val} :=
    read_forall_borel _ (fun a => replayU_membership_borel q hC (hZ l a) l a.1 a.2.1 a.2.2.val)
  have hParam : MeasurableSet {w : W | ∀ a : EdgeAt l, (read w ((b w l).2 a)).1=w.1} :=
    read_forall_borel _ (fun a => measurableSet_eq_fun (hRead l a).fst measurable_fst)
  have hMatch : MeasurableSet {w : W | ∀ a : EdgeAt l, ∀ i : ℕ,
      (read w ((b w l).2 a)).2 i =
        (b w l).1 (castNode a.2.2.property (edgeNode (firstLevel q a.1) i a.2.2.val))} :=
    read_forall_borel _ (fun a => read_forall_borel _ (fun i =>
      measurableSet_eq_fun ((measurable_pi_apply i).comp (hRead l a).snd)
        (hX l (castNode a.2.2.property _))))
  change MeasurableSet {w : W | b w l ∈ buffers q l id (Prod.snd ∘ read w)
    (replayV q (c w) l) (replayU q (c w) l) ∧
    ∀ a, (read w ((b w l).2 a)).1=w.1}
  convert (hVm.inter (hUm.inter hMatch)).inter hParam using 1
  ext w
  simp only [mem_ofPred_eq,mem_inter_iff,buffers,Function.comp_apply]
  exact and_congr_left fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun a => funext_iff

#print axioms readReplay_borel
end InvariantsUniversality.CompactIncompatibility.LecomteGrid

-- exact source: IULecomteAnalyticNoncolorableStock

namespace InvariantsUniversality.CompactIncompatibility.LecomteGrid
open Set Function MeasureTheory TopologicalSpace
open scoped Classical

variable {P : Type u} [TopologicalSpace P] [PolishSpace P]
  [MeasurableSpace P] [BorelSpace P]

def hyperSection (H : Set (P×(ℕ→Baire))) (p : P) : Set (ℕ→Baire) :=
  {s | (p,s)∈H}

def ReflectionAt (H : Set (ℕ→Baire)) : Prop :=
  ∀ B : Set Baire, AnalyticSet B → Independent H B → Small H B

/-- One analytic set of certificates. On fibers where analytic
independent sets have Borel small hulls, it is exactly the set of
noncolorable fibers. No choice of an effective color bank is involved. -/
theorem analytic_noncolorable_certificate (H : Set (P×(ℕ→Baire))) (hH : AnalyticSet H)
    (q : ℕ→Baire) (hq : DenseStemSchedule q) :
    ∃ A : Set P, AnalyticSet A ∧
      (∀ p∈A, ¬ BorelColorable (hyperSection H p)) ∧
      (∀ p, ReflectionAt (hyperSection H p) →
        ¬ BorelColorable (hyperSection H p) → p∈A) := by
  rw [AnalyticSet] at hH
  rcases hH with rfl | ⟨e,he,heExact⟩
  · refine ⟨∅,analyticSet_empty,by simp,?_⟩
    intro p _ hn
    exact False.elim (hn ⟨fun _ => 0,measurable_const,by simp [hyperSection]⟩)
  obtain ⟨decode,hDecode,hSurj⟩ := certificateTape_measurable_decode
  let A := Prod.fst '' {w : P×Baire | ReadReplay q e w.1 (decode w.2)}
  have hA : MeasurableSet {w : P×Baire | ReadReplay q e w.1 (decode w.2)} :=
    (measurable_fst.prodMk (hDecode.comp measurable_snd)) (readReplay_borel q he)
  refine ⟨A,hA.analyticSet.image_of_continuous continuous_fst,?_,?_⟩
  · rintro _ ⟨⟨p,u⟩,hR,rfl⟩ hc
    let R := decode u
    let read := e ∘ TreeLower.Synchronous.syncRead R.1
    let D := {b | (read b).1=p}
    have hrCont : Continuous read := he.comp
      (TreeLower.Synchronous.syncRead_continuous.comp (continuous_const.prodMk continuous_id))
    have hD : IsClosed D := isClosed_eq hrCont.fst continuous_const
    have hDImage : ∀ x∈D, (Prod.snd ∘ read) x∈hyperSection H p := by
      intro x hx
      change (read x).1=p at hx
      change (p,(read x).2)∈H
      rw [← hx,Prod.eta,← heExact]
      exact mem_range_self _
    obtain ⟨f,hf,hfE⟩ := ReplayGrid.homomorphism continuous_id hrCont.snd hD hDImage hR
    obtain ⟨color,hColor,hBad⟩ := hc
    exact lecomte_not_borel_colorable hq ⟨color ∘ f,hColor.comp hf.measurable,
      fun s hs hMono => hBad (f ∘ s) (hfE s hs) hMono⟩
  · intro p hRef hColor
    have hN : (hyperSection H p).Nonempty := by
      by_contra! h
      apply hColor
      exact ⟨fun _ => 0,measurable_const,by simp [h]⟩
    obtain ⟨a,ha⟩ := hN
    have hpRange : (p,a)∈range e := by rw [heExact]; exact ha
    obtain ⟨z,hz⟩ := hpRange
    let D := {b | (e b).1=p}
    have hD : IsClosed D := isClosed_eq he.fst continuous_const
    have hdN : D.Nonempty := ⟨z,congrArg Prod.fst hz⟩
    obtain ⟨r,hr⟩ := TreeLower.Synchronous.closed_nonempty_has_syncReader hD hdN
    let read := e ∘ TreeLower.Synchronous.syncRead r
    have hrCont : Continuous read := he.comp
      (TreeLower.Synchronous.syncRead_continuous.comp (continuous_const.prodMk continuous_id))
    have hMem (w : Baire) : (read w).1=p := by
      have h : TreeLower.Synchronous.syncRead r w∈D := hr ▸ mem_range_self _
      exact h
    have heSection : range (Prod.snd ∘ read)=hyperSection H p := by
      ext s
      constructor
      · rintro ⟨w,rfl⟩
        change (p,(read w).2)∈H
        rw [← hMem w,Prod.eta,← heExact]
        exact mem_range_self _
      · intro hs
        have hPair : (p,s)∈range e := by rw [heExact]; exact hs
        obtain ⟨b,hb⟩ := hPair
        have hb' : b∈range (TreeLower.Synchronous.syncRead r) := hr.symm ▸ (congrArg Prod.fst hb : b∈D)
        obtain ⟨w,rfl⟩ := hb'
        exact ⟨w,congrArg Prod.snd hb⟩
    obtain ⟨c,b,hgrid⟩ := exists_replayGrid_of_not_colorable (hyperSection H p) q id (Prod.snd ∘ read)
      hRef continuous_id hrCont.snd surjective_id heSection hColor
    obtain ⟨u,hu⟩ := hSurj (r,c,b)
    refine ⟨(p,u),?_,rfl⟩
    change ReadReplay q e p (decode u)
    rw [hu]
    exact fun l => ⟨(hgrid l).1,fun a => hMem ((b l).2 a)⟩

#print axioms analytic_noncolorable_certificate
end InvariantsUniversality.CompactIncompatibility.LecomteGrid

-- exact source: IUCompactConflictRawUpperOneBankStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory MeasurableSpace TopologicalSpace
open InvariantsUniversality.CompactIncompatibility
open InvariantsUniversality.CompactIncompatibility.LecomteGrid
open InvariantsUniversality.HKLColoring (graphOf analytic_inter)
open scoped Classical

/-- Raw-code upper with only the effective compact bank still open.
The analytic bad-colorability projection comes from a replayable
positive grid, not an assumption of effective independent coverage. -/
theorem raw_code_upper_given_compact_bank_completeness
    {A : Type u} [Countable A] {P : Type v}
    [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    (tag : ℕ → A ⊕ Bool) (basic : A → Set (ℕ×ℕ)) (hm : ∀ a, MeasurableSet (basic a))
    (bank : ℕ → (P×Baire) → NatSyntax) (hbank : ∀ n, Measurable (bank n))
    (q : ℕ→Baire) (hq : DenseStemSchedule q)
    (wellFormed : Set P) (hWF : AnalyticSet wellFormedᶜ)
    (E : P → Setoid Baire) (eGraph : Set (P×Baire×Baire)) (heGraph : AnalyticSet eGraph)
    (positive negative : Set ((P×Baire)×Baire)) (hpos : AnalyticSet positive) (hneg : AnalyticSet negative)
    (hSigns : ∀ p ∈ wellFormed, ∀ x y, ((p,x),y) ∈ negative ↔ ((p,x),y) ∉ positive)
    (hEquiv : ∀ p ∈ wellFormed, ∀ x y, (p,x,y) ∈ eGraph ↔ E p x y)
    (hEBorel : ∀ p ∈ wellFormed, MeasurableSet (graphOf (E p)))
    (hInv : ∀ p ∈ wellFormed, ∀ x y, E p x y → ∀ z, ((p,x),z) ∈ positive ↔ ((p,y),z) ∈ positive)
    (hCompactCompleteness : ∀ p ∈ wellFormed, RawSectionGood positive p →
      p ∈ GoodCoveredField tag basic bank negative positive) :
    AnalyticSet {p | ¬ (p ∈ wellFormed ∧ RawSectionGood positive p ∧ RawStrictChoice positive (E p) p)} := by
  let H := ParameterEdge (rawColumnBad tag basic bank negative) eGraph (rawColumnGraph tag basic bank)
  have hhA : AnalyticSet H := parameterEdge_analytic _ _ _
    (fun n => invalidCompactColumn_analytic tag basic (bank n) negative hm (hbank n) hneg)
    heGraph (fun n => compactColumnGraph_analytic tag basic (bank n) hm (hbank n))
  obtain ⟨Bad,hBA,hBad,hCert⟩ := analytic_noncolorable_certificate H hhA q hq
  have hGoodA := notGoodCoveredField_analytic tag basic bank negative hm hbank hneg positive hpos
  convert analytic_union_exact (analytic_union_exact hWF hGoodA) hBA using 1
  ext p
  have hBasic (hw : p ∈ wellFormed) (hg : p ∈ GoodCoveredField tag basic bank negative positive) :
      (RawStrictChoice positive (E p) p ↔ BorelColorable (hyperSection H p)) ∧
        ReflectionAt (hyperSection H p) := by
    obtain ⟨K,hKm,hBad,hGraph,hField⟩ := validBank_has_borel_exhaustion tag basic bank positive negative
      hm hbank p (hSigns p hw) hg
    have hHG : {s | (p,s) ∈ H} = conflict (E p) K := by
      ext s
      refine parameterEdge_iff_conflict (rawColumnBad tag basic bank negative) eGraph
        (rawColumnGraph tag basic bank) p (E p) K (hEquiv p hw) hBad ?_ ?_ s
      · intro n hn x
        rcases (validCompactColumn_exact tag basic (bank n) negative p).mp (not_not.mp hn) x with
          ⟨_,⟨T,hT,_⟩,_⟩
        exact ⟨T,hT⟩
      · intro n hn x T hT
        have hGood := ((validCompactColumn_exact tag basic (bank n) negative p).mp (not_not.mp hn) x).2.2 T hT
        exact ⟨hGood.1,hGraph n x T hT hn⟩
    have hKInv (x y : Baire) (hxy : E p x y) : field K x = field K y := by
      rw [hField,hField]
      ext z
      exact hInv p hw _ _ hxy z
    have hChoice : RawStrictChoice positive (E p) p ↔ HasStrictChoice (E p) K := by
      exact exists_congr fun g => and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun x => by rw [hField]; rfl
    change (_ ↔ BorelColorable {s | (p,s) ∈ H}) ∧ ReflectionAt {s | (p,s) ∈ H}
    rw [hHG]
    refine ⟨hChoice.trans (compact_incompatibility_coloring (E p) (hEBorel p hw) K hKm hKInv).2,?_⟩
    intro B hB hBI
    let : MetricSpace Baire := TopologicalSpace.metrizableSpaceMetric Baire
    obtain ⟨emb,hEmb⟩ : ∃ emb : Baire → ℕ → Set.Icc (0 : ℝ) 1, Topology.IsEmbedding emb :=
      Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X:=Baire)
    let Z := ℕ → Set.Icc (0 : ℝ) 1
    let : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
    let K' := mapExhaustion emb hEmb.continuous K
    have hmK : ∀ n, @Measurable Baire (Compacts Z) _ (borel _) (K' n) := by
      let : MeasurableSpace (Compacts Baire) := borel _
      let : BorelSpace (Compacts Baire) := ⟨rfl⟩
      let : MeasurableSpace (Compacts Z) := borel _
      let : BorelSpace (Compacts Z) := ⟨rfl⟩
      exact fun n => hEmb.continuous.compacts_map.measurable.comp (hKm n)
    have hEq : conflict (E p) K' = conflict (E p) K := mapped_conflict emb hEmb.continuous hEmb.injective (E p) K
    obtain ⟨C,hC,hBC,hCI⟩ := analytic_independent_borel_hull (E p) K' (hEBorel p hw) hmK B hB (hEq.symm ▸ hBI)
    exact Small.mono _ (Small.of_independent _ hC (hEq ▸ hCI)) hBC
  have hEquivCode : (p ∈ wellFormed ∧ RawSectionGood positive p ∧ RawStrictChoice positive (E p) p) ↔
      p ∈ wellFormed ∧ p ∈ GoodCoveredField tag basic bank negative positive ∧ p ∉ Bad := by
    constructor
    · rintro ⟨hw,hK,hc⟩
      have hg := hCompactCompleteness p hw hK
      exact ⟨hw,hg,fun hb => hBad p hb ((hBasic hw hg).1.mp hc)⟩
    · rintro ⟨hw,hg,hn⟩
      refine ⟨hw,goodCoveredField_sound tag basic bank negative positive p (hSigns p hw) hg,
        (hBasic hw hg).1.mpr ?_⟩
      by_contra hNo
      exact hn (hCert p (hBasic hw hg).2 hNo)
  rw [mem_ofPred_eq,hEquivCode]
  simp [imp_iff_not_or,or_assoc]

#print axioms raw_code_upper_given_compact_bank_completeness
end InvariantsUniversality.CompactIncompatibility.TreeLower


-- exact source: IUCompactConflictRawUpperFinalStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory TopologicalSpace
open InvariantsUniversality.CompactIncompatibility.LecomteGrid
open InvariantsUniversality.HKLColoring (graphOf)
open PairedSeparator
open scoped Classical

/-- The unconditional raw-code upper, with the validity, field and
equivalence interfaces explicitly bound by its caller. No completeness
of compact or independent banks is assumed. -/
theorem raw_code_upper
    {P : Type u} [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    (write : P→Baire) (read : Baire→P) (hWrite : Measurable write) (hRead : Measurable read)
    (hRound : LeftInverse read write)
    (q : ℕ→Baire) (hq : DenseStemSchedule q)
    (wellFormed : Set P) (hWF : AnalyticSet wellFormedᶜ)
    (E : P → Setoid Baire) (eGraph : Set (P×Baire×Baire)) (heGraph : AnalyticSet eGraph)
    (positive negative : Set ((P×Baire)×Baire))
    (hpos : AnalyticSet positive) (hneg : AnalyticSet negative)
    (hSigns : ∀ p ∈ wellFormed, ∀ x y, ((p,x),y) ∈ negative ↔ ((p,x),y) ∉ positive)
    (hEquiv : ∀ p ∈ wellFormed, ∀ x y, (p,x,y) ∈ eGraph ↔ E p x y)
    (hEBorel : ∀ p ∈ wellFormed, MeasurableSet (graphOf (E p)))
    (hInv : ∀ p ∈ wellFormed, ∀ x y, E p x y → ∀ z, ((p,x),z) ∈ positive ↔ ((p,y),z) ∈ positive) :
    AnalyticSet {p | ¬ (p ∈ wellFormed ∧ RawSectionGood positive p ∧ RawStrictChoice positive (E p) p)} := by
  obtain ⟨bank,hB,hComp⟩ := CompactEnvelope.analytic_field_compact_bank_with_fixed_catalog
    write read hWrite hRead hRound positive negative hpos hneg
  exact raw_code_upper_given_compact_bank_completeness sepDecode digitBasic digitBasic_borel bank hB q hq
    wellFormed hWF E eGraph heGraph positive negative hpos hneg hSigns hEquiv hEBorel hInv
    (fun p hp => hComp p (hSigns p hp))

#print axioms raw_code_upper
end InvariantsUniversality.CompactIncompatibility.TreeLower

-- exact source: IUCompactConflictActualRawPairUpperStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory TopologicalSpace OracleArithmetic
open InvariantsUniversality.HKLColoring (graphOf)
open scoped Classical

variable {A : Type u} {B : Type v}
  (eTag : ℕ→A ⊕ Bool) (pTag : ℕ→B ⊕ Bool)
  (Ebase : A→Set (Baire×Baire)) (Pbase : B→Set (Baire×Baire))

noncomputable def actualPairSetoidValid (c : PairCode)
    (h : c∈WellFormedPair eTag pTag Ebase Pbase) : Setoid Baire :=
  let hE := h.choose
  ⟨fun x y => (x,y)∈decodeAt Ebase (interpretTags eTag c.1) [] hE,
    h.choose_spec.choose_spec.1⟩

noncomputable def actualPairSetoid (c : PairCode) : Setoid Baire :=
  if h : c∈WellFormedPair eTag pTag Ebase Pbase then
    actualPairSetoidValid eTag pTag Ebase Pbase c h else Setoid.ker (id : Baire→Baire)

def pairPositive (s : Bool) : Set ((PairCode×Baire)×Baire) :=
  {x | Signed pTag Pbase s x.1.1.2 (x.1.2,x.2)}

def actualPairGraph : Set (PairCode×Baire×Baire) :=
  {x | Signed eTag Ebase true x.1.1 x.2}

def rawPositivePairCodes : Set PairCode :=
  {c | c∈WellFormedPair eTag pTag Ebase Pbase ∧
    RawSectionGood (pairPositive pTag Pbase true) c ∧
    RawStrictChoice (pairPositive pTag Pbase true) (actualPairSetoid eTag pTag Ebase Pbase c) c}

theorem rawPositivePairCodes_coanalytic [Countable A] [Countable B]
    (hEbase : ∀ a, MeasurableSet (Ebase a)) (hPbase : ∀ a, MeasurableSet (Pbase a))
    (q : ℕ→Baire) (hq : DenseStemSchedule q) :
    AnalyticSet (rawPositivePairCodes eTag pTag Ebase Pbase)ᶜ := by
  have pBB : PolishSpace (Baire×Baire) := by constructor
  have pPC : PolishSpace PairCode := pBB
  have pPCx : PolishSpace (PairCode×Baire) := by constructor
  have : PolishSpace ((PairCode×Baire)×Baire) := by constructor
  have : PolishSpace (PairCode×(Baire×Baire)) := by constructor
  have hWF := malformed_pair_analytic eTag pTag Ebase Pbase hEbase hPbase
  have hGraph : AnalyticSet (actualPairGraph eTag Ebase) :=
    signed_test_analytic continuous_fst.fst continuous_snd eTag Ebase hEbase true
  have hP (b : Bool) : AnalyticSet (pairPositive pTag Pbase b) :=
    signed_test_analytic continuous_fst.fst.snd (continuous_fst.snd.prodMk continuous_snd) pTag Pbase hPbase b
  have hC (c : PairCode) (hc : c∈WellFormedPair eTag pTag Ebase Pbase) (x y : Baire) :
      actualPairSetoid eTag pTag Ebase Pbase c x y ↔
        (x,y)∈decodeAt Ebase (interpretTags eTag c.1) [] hc.choose := by
    have he : actualPairSetoid eTag pTag Ebase Pbase c =
        actualPairSetoidValid eTag pTag Ebase Pbase c hc := by
      unfold actualPairSetoid
      exact dite_eq_left hc
    have hDef : actualPairSetoidValid eTag pTag Ebase Pbase c hc x y ↔
        (x,y)∈decodeAt Ebase (interpretTags eTag c.1) [] hc.choose := Iff.rfl
    exact he.symm ▸ hDef
  have hSigns (c : PairCode) (hc : c ∈ WellFormedPair eTag pTag Ebase Pbase) (x y : Baire) :
      ((c,x),y)∈pairPositive pTag Pbase false ↔ ((c,x),y)∉pairPositive pTag Pbase true :=
    (truthNegative_iff Pbase hc.choose_spec.choose (x,y)).trans
      (not_congr (truthPositive_iff Pbase hc.choose_spec.choose (x,y)).symm)
  have hEquiv (c : PairCode) (hc : c ∈ WellFormedPair eTag pTag Ebase Pbase) (x y : Baire) :
      (c,x,y)∈actualPairGraph eTag Ebase ↔ actualPairSetoid eTag pTag Ebase Pbase c x y :=
    (truthPositive_iff Ebase hc.choose (x,y)).trans (hC c hc x y).symm
  have hEBorel (c : PairCode) (hc : c ∈ WellFormedPair eTag pTag Ebase Pbase) :
      MeasurableSet (graphOf (actualPairSetoid eTag pTag Ebase Pbase c)) := by
    convert decodeAt_measurable Ebase hEbase hc.choose using 1
    ext z
    exact hC c hc z.1 z.2
  have hInv (c : PairCode) (hc : c ∈ WellFormedPair eTag pTag Ebase Pbase) (x y : Baire)
      (hxy : actualPairSetoid eTag pTag Ebase Pbase c x y) (z : Baire) :
      ((c,x),z)∈pairPositive pTag Pbase true ↔ ((c,y),z)∈pairPositive pTag Pbase true :=
    (truthPositive_iff Pbase hc.choose_spec.choose (x,z)).trans
      ((hc.choose_spec.choose_spec.2 x y z ((hC c hc x y).mp hxy)).trans
        (truthPositive_iff Pbase hc.choose_spec.choose (y,z)).symm)
  exact raw_code_upper
    (fun c => interleave c.1 c.2) (fun p => (evenTape p,oddTape p))
    CompactEnvelope.interleave_continuous.measurable
    (CompactEnvelope.evenTape_continuous.prodMk CompactEnvelope.oddTape_continuous).measurable
    (fun c => by simp) q hq _ hWF (actualPairSetoid eTag pTag Ebase Pbase)
    _ hGraph _ _ (hP true) (hP false) hSigns hEquiv hEBorel hInv

#print axioms rawPositivePairCodes_coanalytic
end InvariantsUniversality.CompactIncompatibility.TreeLower

-- exact source: IUCompactConflictUniversalWideSyntaxStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function TopologicalSpace MeasureTheory
open scoped Classical

abbrev BaireRectangle := List ℕ×List ℕ

def baireRectangle (r : BaireRectangle) : Set (Baire×Baire) :=
  wordCylinder r.1 ×ˢ wordCylinder r.2

theorem baireRectangle_basis : IsTopologicalBasis (range baireRectangle) := by
  convert wordCylinder_basis.prod wordCylinder_basis using 1
  ext s
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨_,⟨r.1,rfl⟩,_,⟨r.2,rfl⟩,rfl⟩
  · rintro ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩
    exact ⟨(u,v),rfl⟩

def completeBase {A : Type u} (base : A→Set (Baire×Baire)) :
    A ⊕ BaireRectangle → Set (Baire×Baire)
  | .inl a => base a
  | .inr r => baireRectangle r

theorem completeBase_borel {A : Type u} {base : A→Set (Baire×Baire)}
    (hBase : ∀ a, MeasurableSet (base a)) (a : A ⊕ BaireRectangle) :
    MeasurableSet (completeBase base a) := by
  cases a with
  | inl a => exact hBase a
  | inr r =>
    exact (wordCylinder_clopen r.1).isClosed.measurableSet.prod ((wordCylinder_clopen r.2).isClosed.measurableSet)

def completeTag {A : Type u} (tag : ℕ→A⊕Bool) (n : ℕ) :
    (A ⊕ BaireRectangle) ⊕ Bool :=
  if n%2=0 then (tag (n/2)).map Sum.inl id
  else .inl (.inr (wordAt (Nat.unpair (n/2)).1, wordAt (Nat.unpair (n/2)).2))

theorem completeTag_contains_rectangles {A : Type u} (tag : ℕ→A⊕Bool) (r : BaireRectangle) :
    ∃ n, completeTag tag n = Sum.inl (Sum.inr r) := by
  obtain ⟨i,hi⟩ := wordAt_surjective r.1
  obtain ⟨j,hj⟩ := wordAt_surjective r.2
  let k := Nat.pair i j
  have hOdd : (2*k+1)%2≠0 := by omega
  have hHalf : (2*k+1)/2=k := by omega
  refine ⟨2*k+1,?_⟩
  simp only [completeTag,ite_eq_right hOdd,hHalf,k,Nat.unpair_pair,hi,hj]

def evenCode (c : NatSyntax) : NatSyntax := fun i => 2*c i

theorem evenCode_continuous : Continuous evenCode :=
  continuous_pi fun i => (continuous_of_discreteTopology (f:=fun n : ℕ => 2*n)).comp
    (continuous_apply i)

theorem evenCode_syntax {A : Type u} (tag : ℕ→A⊕Bool) (c : NatSyntax) :
    interpretTags (completeTag tag) (evenCode c) = mapRawAtoms Sum.inl (interpretTags tag c) := by
  funext w
  have hEven : (2*c (Encodable.encode w))%2=0 := by omega
  have hHalf : 2*c (Encodable.encode w)/2=c (Encodable.encode w) := by omega
  simp only [interpretTags,completeTag,evenCode,hEven,ite_true,hHalf,mapRawAtoms]

theorem evenCode_decode {A : Type u} (tag : ℕ→A⊕Bool) (base : A→Set (Baire×Baire))
    (c : NatSyntax) (h : rawValid (interpretTags tag c)) :
    ∃ h' : rawValid (interpretTags (completeTag tag) (evenCode c)),
      decodeAt (completeBase base) (interpretTags (completeTag tag) (evenCode c)) [] h' =
        decodeAt base (interpretTags tag c) [] h := by
  rw [evenCode_syntax]
  exact ⟨mapRawAtoms_acc Sum.inl _ h,mapRawAtoms_decode Sum.inl (completeBase base) _ h⟩

def includePairCode (c : PairCode) : PairCode := (evenCode c.1,evenCode c.2)

theorem includePairCode_continuous : Continuous includePairCode :=
  (evenCode_continuous.comp continuous_fst).prodMk (evenCode_continuous.comp continuous_snd)

/-- Extend the fixed-lower subalphabet by a full generating Baire
basis, without affecting any relation, allowed point or validity of
a well-formed input. -/
theorem includePairCode_semantics {A : Type u} {B : Type v}
    {e : ℕ→A⊕Bool} {p : ℕ→B⊕Bool}
    {E : A→Set (Baire×Baire)} {P : B→Set (Baire×Baire)}
    {c : PairCode} (h : c∈WellFormedPair e p E P) :
    includePairCode c∈WellFormedPair (completeTag e) (completeTag p) (completeBase E) (completeBase P) ∧
    actualPairSetoid (completeTag e) (completeTag p) (completeBase E) (completeBase P) (includePairCode c) =
      actualPairSetoid e p E P c ∧
    ∀ x y, ((includePairCode c,x),y)∈pairPositive (completeTag p) (completeBase P) true ↔
      ((c,x),y)∈pairPositive p P true := by
  let hE := h.choose
  let hP := h.choose_spec.choose
  obtain ⟨hE',hEe⟩ := evenCode_decode e E c.1 hE
  obtain ⟨hP',hPe⟩ := evenCode_decode p P c.2 hP
  have hNew : includePairCode c∈WellFormedPair (completeTag e) (completeTag p)
      (completeBase E) (completeBase P) := by
    refine ⟨hE',hP',?_,?_⟩
    · change Equivalence (fun x y => (x,y)∈decodeAt (completeBase E) _ [] hE')
      rw [hEe]
      exact h.choose_spec.choose_spec.1
    · intro x y z hz
      change (x,y)∈decodeAt (completeBase E) _ [] hE' at hz
      rw [hEe] at hz
      change ((x,z)∈decodeAt (completeBase P) _ [] hP' ↔
        (y,z)∈decodeAt (completeBase P) _ [] hP')
      rw [hPe]
      exact h.choose_spec.choose_spec.2 x y z hz
  have hOldSetoid : actualPairSetoid e p E P c=actualPairSetoidValid e p E P c h := by
    unfold actualPairSetoid
    exact dite_eq_left h
  have hNewSetoid : actualPairSetoid (completeTag e) (completeTag p) (completeBase E) (completeBase P)
      (includePairCode c) =
      actualPairSetoidValid (completeTag e) (completeTag p) (completeBase E) (completeBase P)
        (includePairCode c) hNew := by
    unfold actualPairSetoid
    exact dite_eq_left hNew
  refine ⟨hNew,?_ ,?_⟩
  · rw [hNewSetoid,hOldSetoid]
    ext x y
    change (x,y)∈decodeAt (completeBase E) _ [] hE' ↔
      (x,y)∈decodeAt E (interpretTags e c.1) [] hE
    rw [hEe]
  · intro x y
    exact (truthPositive_iff (completeBase P) hP' (x,y)).trans
      ((Set.ext_iff.mp hPe (x,y)).trans (truthPositive_iff P hP (x,y)).symm)

#print axioms baireRectangle_basis
#print axioms includePairCode_semantics
end InvariantsUniversality.CompactIncompatibility.TreeLower

-- exact source: IUCompactConflictForwardStock

namespace InvariantsUniversality.CompactIncompatibility
open Set Function MeasureTheory MeasurableSpace TopologicalSpace
open InvariantsUniversality.HKLColoring
open scoped Classical

section
variable {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
variable {Y : Type v} [MetricSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [Nonempty Y]

theorem compact_target_continuous_conflict (q : ℕ → Baire)
    (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (K : ℕ → X → Compacts Y) (hK : ∀ n, @Measurable X (Compacts Y) _ (borel _) (K n))
    (h : ¬ BorelColorable (conflict E K)) :
    ∃ f : stableDomain q → X, Continuous f ∧ ∀ s ∈ lecomteEdges q, f ∘ s ∈ conflict E K := by
  let H := conflict E K
  have hH : H.Nonempty := by
    by_contra! hH
    exact h ⟨fun _ => 0,measurable_const,fun s hs => False.elim (by change s ∈ H at hs; rw [hH] at hs; exact hs)⟩
  let : Nonempty X := ⟨hH.some 0⟩
  obtain ⟨g,hg,hgS⟩ := PolishSpace.exists_nat_nat_continuous_surjective X
  have hA : AnalyticSet H := (compact_conflict_borel hE hK).analyticSet
  rw [AnalyticSet] at hA
  rcases hA with he | ⟨e,he,heRange⟩
  · exact False.elim (hH.ne_empty he)
  refine LecomteGrid.positive_grid_yields_homomorphism H q g e ?_ hg he hgS heRange h
  intro A ha hI
  obtain ⟨B,hBm,hAB,hBI⟩ := analytic_independent_borel_hull E K hE hK A ha hI
  exact Small.mono H (Small.of_independent H hBm hBI) hAB

end

/-- Exact obstruction arm of Compact incompatibility, with the original
arbitrary Polish output and the actual unrestricted compact exhaustion. -/
theorem compact_incompatibility_continuous_obstruction
    {X : Type u} {Y : Type v} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (q : ℕ → Baire) (hq : DenseStemSchedule q)
    (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (K : ℕ → X → Compacts Y) (hK : ∀ n, @Measurable X (Compacts Y) _ (borel _) (K n))
    (hKI : ∀ x y, E x y → field K x = field K y) :
    (¬ HasStrictChoice E K) ↔
      ∃ f : stableDomain q → X, Continuous f ∧ ∀ s ∈ lecomteEdges q, f ∘ s ∈ conflict E K := by
  have hColor := (compact_incompatibility_coloring E hE K hK hKI).2
  constructor
  · intro h
    let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
    obtain ⟨emb,hEmb⟩ : ∃ emb : Y → ℕ → Set.Icc (0 : ℝ) 1, Topology.IsEmbedding emb :=
      Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := Y)
    let Z := ℕ → Set.Icc (0 : ℝ) 1
    let : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
    let K' := mapExhaustion emb hEmb.continuous K
    have hmK : ∀ n, @Measurable X (Compacts Z) _ (borel _) (K' n) := by
      let : MeasurableSpace (Compacts Y) := borel _
      let : BorelSpace (Compacts Y) := ⟨rfl⟩
      let : MeasurableSpace (Compacts Z) := borel _
      let : BorelSpace (Compacts Z) := ⟨rfl⟩
      exact fun n => hEmb.continuous.compacts_map.measurable.comp (hK n)
    have hEq : conflict E K' = conflict E K := mapped_conflict emb hEmb.continuous hEmb.injective E K
    rw [← hEq]
    exact compact_target_continuous_conflict q E hE K' hmK
      (fun hc => h (hColor.mpr (hEq ▸ hc)))
  · rintro ⟨f,hf,hEdges⟩ h
    obtain ⟨c,hcm,hc⟩ := hColor.mp h
    apply lecomte_not_borel_colorable hq
    refine ⟨c ∘ f,hcm.comp hf.measurable,fun s hs => ?_⟩
    exact hc _ (hEdges s hs)

#print axioms compact_incompatibility_continuous_obstruction
end InvariantsUniversality.CompactIncompatibility


-- exact source: IUCompactConflictFixedLecomteStock

namespace InvariantsUniversality.CompactIncompatibility
open Set Function MeasureTheory TopologicalSpace
open InvariantsUniversality.HKLColoring
open scoped Classical

/-- A single explicit schedule of the form used in Lecomte's statement.
The n-th stem reads the first n digits, padding finite words by zero.
Every prescribed finite stem occurs arbitrarily far out. -/
def fixedLecomteSchedule (n i : ℕ) : ℕ :=
  ((TreeLower.wordAt (Nat.unpair n).1)[i]?).getD 0

theorem fixedLecomteSchedule_dense : DenseStemSchedule fixedLecomteSchedule := by
  intro k x
  let w := (LecomteGrid.prefixAt x k).val
  obtain ⟨a,ha⟩ := TreeLower.wordAt_surjective w
  refine ⟨Nat.pair a k,Nat.right_le_pair _ _,fun i hi => ?_⟩
  have hiw : i < w.length := by simpa [w,(LecomteGrid.prefixAt x k).property] using hi
  simp only [fixedLecomteSchedule,Nat.unpair_pair,ha,List.getElem?_eq_getElem hiw,Option.getD_some]
  dsimp [w,LecomteGrid.prefixAt,LecomteGrid.firstLevel] at hiw ⊢
  simp only [List.getElem_ofFn]

theorem compact_incompatibility_fixed_obstruction
    {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (K : ℕ → X → Compacts Y) (hK : ∀ n, @Measurable X (Compacts Y) _ (borel _) (K n))
    (hKI : ∀ x y, E x y → field K x = field K y) :
    (¬ HasStrictChoice E K) ↔
      ∃ f : stableDomain fixedLecomteSchedule → X, Continuous f ∧
        ∀ s ∈ lecomteEdges fixedLecomteSchedule, f ∘ s ∈ conflict E K :=
  compact_incompatibility_continuous_obstruction fixedLecomteSchedule fixedLecomteSchedule_dense
    E hE K hK hKI

#print axioms fixedLecomteSchedule_dense
#print axioms compact_incompatibility_fixed_obstruction
end InvariantsUniversality.CompactIncompatibility


-- exact source: IUCompactConflictBaireComplexityStock

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory TopologicalSpace
open InvariantsUniversality.HKLColoring (graphOf)
open scoped Classical

instance : Countable Atom :=
  Function.Injective.countable (f:=encodeAtom) (fun _ _ h => by
    simpa only [decodeAtom_encodeAtom] using congrArg decodeAtom h)

def fixedPositiveBairePairCodes : Set PairCode :=
  rawPositivePairCodes (completeTag decodePairTag) (completeTag decodeWideTag)
    (completeBase widePairBasic) (completeBase wideFieldBasic)

theorem countable_section_packed_compacts {S : Set Baire} (hS : S.Countable) :
    ∃ K : ℕ→Compacts Baire, S=⋃ i, (K i : Set Baire) := by
  let : Countable S := hS
  have hCover : (⋃ x : S, ({x.val} : Set Baire))=S := by ext x; simp
  have hK := isSigmaCompact_iUnion_of_isCompact (fun x : S => ({x.val} : Set Baire))
    (fun _ => isCompact_singleton)
  rw [hCover] at hK
  obtain ⟨K,hK,hEq⟩ := hK
  exact ⟨fun i => ⟨K i,hK i⟩,hEq.symm⟩

/-- Literal raw pair syntax: same upper and lower code universe. The
hardness maps are continuous with exactly one fixed raw equivalence
entry and nonempty, countable sections throughout their ranges. -/
theorem fixed_hyperfinite_raw_positive_complete :
    AnalyticSet fixedPositiveBairePairCodesᶜ ∧ DJK.Hyperfinite fixedBaireRelation ∧
      ∀ S : Set Baire, AnalyticSet Sᶜ →
        ∃ f : Baire→PairCode, Continuous f ∧ (∀ a, (f a).1=evenCode fixedRawPair) ∧
          ∀ a, f a∈WellFormedPair (completeTag decodePairTag) (completeTag decodeWideTag)
            (completeBase widePairBasic) (completeBase wideFieldBasic) ∧
            actualPairSetoid (completeTag decodePairTag) (completeTag decodeWideTag)
              (completeBase widePairBasic) (completeBase wideFieldBasic) (f a) = fixedBaireRelation ∧
            (a∈S ↔ f a∈fixedPositiveBairePairCodes) ∧
            ∀ x, ({y | ((f a,x),y)∈pairPositive (completeTag decodeWideTag) (completeBase wideFieldBasic) true} : Set Baire).Nonempty ∧
              ({y | ((f a,x),y)∈pairPositive (completeTag decodeWideTag) (completeBase wideFieldBasic) true} : Set Baire).Countable := by
  refine ⟨rawPositivePairCodes_coanalytic (completeTag decodePairTag) (completeTag decodeWideTag)
      (completeBase widePairBasic) (completeBase wideFieldBasic)
      (completeBase_borel widePairBasic_borel) (completeBase_borel wideFieldBasic_borel)
      fixedLecomteSchedule fixedLecomteSchedule_dense,
      fixedBaireRelation_hyperfinite,fun S hS => ?_⟩
  obtain ⟨f,hf,hFix,hHard⟩ := fixedBaire_actual_pair_hardness hS
  refine ⟨includePairCode ∘ f,includePairCode_continuous.comp hf,fun a => congrArg evenCode (hFix a),?_⟩
  intro a
  obtain ⟨hw,hP,hChoice,hSect⟩ := hHard a
  obtain ⟨hw',hr',hread⟩ := includePairCode_semantics hw
  have hfield (x y : Baire) :
      ((includePairCode (f a),x),y)∈pairPositive (completeTag decodeWideTag)
        (completeBase wideFieldBasic) true ↔
        (x,y)∈decodeAt wideFieldBasic (interpretTags decodeWideTag (f a).2) [] hP :=
    (hread x y).trans (truthPositive_iff wideFieldBasic hP (x,y))
  have hSects (x : Baire) :
      ({y | ((includePairCode (f a),x),y)∈pairPositive (completeTag decodeWideTag) (completeBase wideFieldBasic) true} : Set Baire).Nonempty ∧
      ({y | ((includePairCode (f a),x),y)∈pairPositive (completeTag decodeWideTag) (completeBase wideFieldBasic) true} : Set Baire).Countable := by
    have he : {y | ((includePairCode (f a),x),y)∈pairPositive (completeTag decodeWideTag)
          (completeBase wideFieldBasic) true} =
        {y | (x,y)∈decodeAt wideFieldBasic (interpretTags decodeWideTag (f a).2) [] hP} :=
      Set.ext (hfield x)
    simpa only [he] using hSect x
  have hr : actualPairSetoid decodePairTag decodeWideTag widePairBasic wideFieldBasic (f a) =
      fixedBaireRelation := by
    have hSetoid : actualPairSetoid decodePairTag decodeWideTag widePairBasic wideFieldBasic (f a) =
        actualPairSetoidValid decodePairTag decodeWideTag widePairBasic wideFieldBasic (f a) hw := by
      unfold actualPairSetoid
      exact dite_eq_left hw
    rw [hSetoid]
    have H (c : NatSyntax) (hc : rawValid (interpretTags decodePairTag c)) (he : c=fixedRawPair) :
        decodeAt widePairBasic (interpretTags decodePairTag c) [] hc = {q | fixedBaireRelation q.1 q.2} := by
      subst c
      exact widePairCode_decode.choose_spec
    ext x y
    change (x,y)∈decodeAt widePairBasic (interpretTags decodePairTag (f a).1) [] hw.choose ↔ _
    exact Set.ext_iff.mp (H _ _ (hFix a)) _
  have hGood : RawSectionGood (pairPositive (completeTag decodeWideTag)
      (completeBase wideFieldBasic) true) (includePairCode (f a)) :=
    fun x => ⟨(hSects x).1,countable_section_packed_compacts (hSects x).2⟩
  have hRel := hr'.trans hr
  refine ⟨hw',hRel,?_ ,hSects⟩
  rw [hChoice]
  change _ ↔ includePairCode (f a) ∈ rawPositivePairCodes (completeTag decodePairTag)
    (completeTag decodeWideTag) (completeBase widePairBasic) (completeBase wideFieldBasic)
  simp only [rawPositivePairCodes,mem_ofPred_eq,hw',hGood,true_and,RawStrictChoice]
  apply exists_congr
  intro g
  apply and_congr Iff.rfl
  exact and_congr (by rw [hRel]) (forall_congr' fun x => (hfield x (g x)).symm)

#print axioms fixed_hyperfinite_raw_positive_complete
end InvariantsUniversality.CompactIncompatibility.TreeLower

-- exact source: IUCompactConflictPrinted961Stock

namespace InvariantsUniversality.CompactIncompatibility
open Set Function MeasureTheory TopologicalSpace TreeLower
open InvariantsUniversality.HKLColoring (graphOf)
open scoped Classical

/-- The supplied-exhaustion portion of Theorem 9.6.1, using its actual
invariant field, arbitrary Polish domains and the single fixed
Lecomte hypergraph. -/
theorem printed_compact_incompatibility_ordinary
    {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (P : Set (X×Y)) (_hP : MeasurableSet P) (_hNonempty : ∀ x, ∃ y, (x,y)∈P)
    (hInv : ∀ x y, E x y → ∀ z, (x,z)∈P ↔ (y,z)∈P)
    (K : ℕ→X→Compacts Y) (hK : ∀ n, @Measurable X (Compacts Y) _ (borel _) (K n))
    (hExh : ∀ x, {y | (x,y)∈P} = field K x) :
    MeasurableSet (conflict E K) ∧
      ((∃ g : X→Y, Measurable g ∧ (∀ x y, E x y→g x=g y) ∧ ∀ x, (x,g x)∈P) ↔
        BorelColorable (conflict E K)) ∧
      ((¬ ∃ g : X→Y, Measurable g ∧ (∀ x y, E x y→g x=g y) ∧ ∀ x, (x,g x)∈P) ↔
        ∃ f : stableDomain fixedLecomteSchedule→X, Continuous f ∧
          ∀ s∈lecomteEdges fixedLecomteSchedule, f ∘ s ∈ conflict E K) := by
  have hKI (x y : X) (h : E x y) : field K x=field K y := by
    rw [← hExh x,← hExh y]
    exact Set.ext (hInv x y h)
  have hChoice : (∃ g : X→Y, Measurable g ∧ (∀ x y, E x y→g x=g y) ∧
      ∀ x, (x,g x)∈P) ↔ HasStrictChoice E K := by
    apply exists_congr
    intro g
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => Set.ext_iff.mp (hExh x) (g x)
  have h := compact_incompatibility_coloring E hE K hK hKI
  exact ⟨h.1,hChoice.trans h.2,(not_congr hChoice).trans
    (compact_incompatibility_fixed_obstruction E hE K hK hKI)⟩

structure PrintedCompactIncompatibility : Prop where
  ordinary :
    ∀ {X : Type u} {Y : Type v}
      [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (E : Setoid X) (_hE : MeasurableSet (graphOf E))
      (P : Set (X×Y)) (_hP : MeasurableSet P) (_hNonempty : ∀ x, ∃ y, (x,y)∈P)
      (_hInv : ∀ x y, E x y → ∀ z, (x,z)∈P ↔ (y,z)∈P)
      (K : ℕ→X→Compacts Y) (_hK : ∀ n, @Measurable X (Compacts Y) _ (borel _) (K n))
      (_hExh : ∀ x, {y | (x,y)∈P} = field K x),
      MeasurableSet (conflict E K) ∧
        ((∃ g : X→Y, Measurable g ∧ (∀ x y, E x y→g x=g y) ∧ ∀ x, (x,g x)∈P) ↔
          BorelColorable (conflict E K)) ∧
        ((¬ ∃ g : X→Y, Measurable g ∧ (∀ x y, E x y→g x=g y) ∧ ∀ x, (x,g x)∈P) ↔
          ∃ f : stableDomain fixedLecomteSchedule→X, Continuous f ∧
            ∀ s∈lecomteEdges fixedLecomteSchedule, f ∘ s ∈ conflict E K)
  coanalytic_codes : AnalyticSet fixedPositiveBairePairCodesᶜ
  fixed_hyperfinite : DJK.Hyperfinite fixedBaireRelation
  hard_codes : ∀ S : Set Baire, AnalyticSet Sᶜ →
    ∃ f : Baire→PairCode, Continuous f ∧ (∀ a, (f a).1=evenCode fixedRawPair) ∧
      ∀ a, f a∈WellFormedPair (completeTag decodePairTag) (completeTag decodeWideTag)
        (completeBase widePairBasic) (completeBase wideFieldBasic) ∧
        actualPairSetoid (completeTag decodePairTag) (completeTag decodeWideTag)
          (completeBase widePairBasic) (completeBase wideFieldBasic) (f a)=fixedBaireRelation ∧
        (a∈S ↔ f a∈fixedPositiveBairePairCodes) ∧
        ∀ x, ({y | ((f a,x),y)∈pairPositive (completeTag decodeWideTag) (completeBase wideFieldBasic) true} : Set Baire).Nonempty ∧
          ({y | ((f a,x),y)∈pairPositive (completeTag decodeWideTag) (completeBase wideFieldBasic) true} : Set Baire).Countable

theorem printed_theorem_9_6_1 : PrintedCompactIncompatibility.{u,v} :=
  ⟨@printed_compact_incompatibility_ordinary, fixed_hyperfinite_raw_positive_complete.1,
    fixed_hyperfinite_raw_positive_complete.2.1,fixed_hyperfinite_raw_positive_complete.2.2⟩

#print axioms printed_theorem_9_6_1
end InvariantsUniversality.CompactIncompatibility

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory MeasurableSpace TopologicalSpace
open scoped Classical

theorem every_generated_set_has_rawCode {A : Type u} {Y : Type v} (basic : A → Set Y)
    (a₀ : A) (h0 : basic a₀ = ∅) (S : Set Y)
    (hS : MeasurableSet[generateFrom (range basic)] S) :
    ∃ c : Syntax A, ∃ h : rawValid c, decodeRoot basic c h = S := by
  classical
  induction S,hS using generateFrom_induction with
  | hC B hB m =>
    obtain ⟨a,rfl⟩ := hB
    exact ⟨leaf a,raw_valid_leaf a,decodeRoot_leaf _ _⟩
  | empty => exact ⟨leaf a₀,raw_valid_leaf a₀,(decodeRoot_leaf _ _).trans h0⟩
  | compl B hB ih =>
    obtain ⟨c,hc,he⟩ := ih
    exact ⟨negate c,raw_valid_negate hc,(decodeRoot_negate _ _ _).trans (congrArg (·ᶜ) he)⟩
  | iUnion B hB ih =>
    choose c hc he using ih
    exact ⟨join c,raw_valid_join hc,(decodeRoot_join _ _ _).trans (iUnion_congr he)⟩

theorem interpretTags_surj {A : Type u} (tag : ℕ → A ⊕ Bool) (hTag : Surjective tag) :
    Surjective (interpretTags tag) := by
  intro c
  choose t ht using hTag
  refine ⟨fun n => t (c (wordAt n)),?_⟩
  funext w
  simp [interpretTags,wordAt,ht]

/-- Exact ordinary code grammar adequacy, not parameter-effective
completeness. Every Borel set over the supplied alphabet occurs, and only
Borel sets are read by valid unbounded codes. -/
theorem every_generated_set_has_numericCode {A : Type u} {Y : Type v} (basic : A → Set Y)
    (a₀ : A) (h0 : basic a₀ = ∅) (tag : ℕ → A ⊕ Bool) (hTag : Surjective tag) (S : Set Y) :
    MeasurableSet[generateFrom (range basic)] S ↔
      ∃ c : NatSyntax, ∃ h : rawValid (interpretTags tag c), decodeRoot basic (interpretTags tag c) h = S := by
  constructor
  · intro hS
    obtain ⟨c,hc,he⟩ := every_generated_set_has_rawCode basic a₀ h0 S hS
    obtain ⟨p,rfl⟩ := interpretTags_surj tag hTag c
    exact ⟨p,hc,he⟩
  · rintro ⟨c,hc,rfl⟩
    let : MeasurableSpace Y := generateFrom (range basic)
    exact decodeAt_measurable basic (fun a => measurableSet_generateFrom (mem_range_self a))
      hc

/-- Every actual real has an ordinary valid digit reader. The effective
application still needs the very same code to be in the fixed oracle
catalogue for the corresponding parameter, rather than this existential
choice of an arbitrary real code. -/
theorem ordinary_numeric_digit_reader (z : Baire) :
    ∃ p : NatSyntax, p ∉ InvalidDigitReader
      (fun n : ℕ => if n=0 then Sum.inr false else if n=1 then .inr true
        else .inl (if n=2 then none else some (Nat.unpair (n-3))))
      (fun r : Option (ℕ × ℕ) => match r with | none => ∅ | some a => {a}) ∧
    (p,z) ∈ ReadGraph
      (fun n : ℕ => if n=0 then Sum.inr false else if n=1 then .inr true
        else .inl (if n=2 then none else some (Nat.unpair (n-3))))
      (fun r : Option (ℕ × ℕ) => match r with | none => ∅ | some a => {a}) := by
  let tag (n : ℕ) : Option (ℕ × ℕ) ⊕ Bool :=
    if n=0 then Sum.inr false else if n=1 then .inr true
        else .inl (if n=2 then none else some (Nat.unpair (n-3)))
  let basic (r : Option (ℕ × ℕ)) : Set (ℕ × ℕ) :=
    match r with | none => ∅ | some a => {a}
  have hTag : Surjective tag := by
    rintro ((_ | a) | (_ | _))
    · exact ⟨2,rfl⟩
    · refine ⟨Nat.pair a.1 a.2 + 3,?_⟩
      have h1 : Nat.pair a.1 a.2 + 3 ≠ 1 := by omega
      have h2 : Nat.pair a.1 a.2 + 3 ≠ 2 := by omega
      simp [tag,h1,h2]
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  let c : Syntax (Option (ℕ × ℕ)) := join fun k => leaf (some (k,z k))
  have hC : rawValid c := raw_valid_join fun _ => raw_valid_leaf _
  obtain ⟨p,hp⟩ := interpretTags_surj tag hTag c
  have hV : rawValid (interpretTags tag p) := hp.symm ▸ hC
  have hE : decodeRoot basic (interpretTags tag p) hV = ⋃ k : ℕ, ({(k,z k)} : Set (ℕ×ℕ)) :=
    (decodeRoot_congr _ hp _ hC).trans (by
      rw [decodeRoot_join basic (fun k => leaf (some (k,z k))) (fun k => raw_valid_leaf (some (k,z k)))]
      exact iUnion_congr fun k => decodeRoot_leaf _ _)
  have hPos (k d : ℕ) : (p,k,d) ∈ ReadSign tag basic true ↔ z k=d := by
    exact (truthPositive_iff basic hV (k,d)).trans (by
      change ((k,d) ∈ decodeRoot basic (interpretTags tag p) hV) ↔ _
      rw [hE]
      simp [eq_comm])
  have hNeg (k d : ℕ) : (p,k,d) ∈ ReadSign tag basic false ↔ z k≠d := by
    exact (truthNegative_iff basic hV (k,d)).trans (not_congr (by
      change ((k,d) ∈ decodeRoot basic (interpretTags tag p) hV) ↔ _
      rw [hE]
      simp [eq_comm]))
  change ∃ p, p ∉ InvalidDigitReader tag basic ∧ (p,z) ∈ ReadGraph tag basic
  refine ⟨p,?_,fun k => (hPos k (z k)).mpr rfl⟩
  rintro (hn | ⟨k,d,e,hd,hkd,hke⟩ | ⟨k,h⟩)
  · exact hn hV
  · exact hd (((hPos k d).mp hkd).symm.trans ((hPos k e).mp hke))
  · exact ((hNeg k (z k)).mp (h (z k))) rfl

#print axioms every_generated_set_has_numericCode
#print axioms ordinary_numeric_digit_reader
end InvariantsUniversality.CompactIncompatibility.TreeLower


namespace InvariantsUniversality.CompactRandomChoice
open Set Function Topology TopologicalSpace Filter
open scoped Classical

abbrev Baire := ℕ→ℕ
abbrev CapChoices := ℕ→ℕ→Bool

def capBitSum (p : ℕ×(ℕ→Bool)) : ℕ :=
  ∑ j ∈ Finset.range p.1, if p.2 j then 1 else 0

theorem capBitSum_continuous : Continuous capBitSum := by
  apply continuous_prod_of_discrete_left.mpr
  intro n
  change Continuous (fun c : ℕ→Bool => ∑ j ∈ Finset.range n, (if c j then 1 else 0 : ℕ))
  apply continuous_finsetSum
  intro j _
  exact (continuous_of_discreteTopology (f:=fun b : Bool => if b then 1 else 0)).comp
    (continuous_apply j)

theorem capBitSum_le (n : ℕ) (c : ℕ→Bool) : capBitSum (n,c)≤n := by
  calc
    capBitSum (n,c) ≤ ∑ _ ∈ Finset.range n, (1:ℕ) :=
      Finset.sum_le_sum fun i _=>by
        change (if c i then 1 else 0 : ℕ) ≤ 1
        split <;> simp
    _=n := by simp

theorem capBitSum_exact (n d : ℕ) (hd : d≤n) :
    capBitSum (n,fun j=>decide (j<d)) = d := by
  have hF : (Finset.range n).filter (fun j=>j<d)=Finset.range d := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  change (∑ j ∈ Finset.range n, if decide (j<d) then (1:ℕ) else 0)=d
  simp only [decide_eq_true_eq,← Finset.sum_filter,hF,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  rfl

def capRead (p : Baire×CapChoices) : Baire :=
  fun i=>capBitSum (p.1 i,p.2 i)

theorem capRead_continuous : Continuous capRead := by
  exact continuous_pi fun i=>capBitSum_continuous.comp
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

theorem capRead_values (a b : Baire) :
    (∃ v,capRead (a,v)=b) ↔ ∀ i,b i≤a i := by
  constructor
  · rintro ⟨v,rfl⟩
    exact fun i=>capBitSum_le _ _
  · intro h
    refine ⟨fun i j=>decide (j<b i),?_⟩
    funext i
    exact capBitSum_exact _ _ (h i)

variable {P : Type u} {Y : Type v} [TopologicalSpace P] [T2Space P]
  [TopologicalSpace Y] [T2Space Y]

def capImage (F : Baire→P×Y) (p : P) (a : Baire) : Set Y :=
  { y | ∃ b : Baire, (∀ i,b i≤a i) ∧ F b=(p,y) }

theorem capImage_closedGraph (F : Baire→P×Y) (hF : Continuous F) :
    IsClosed {t : (P×Baire)×Y | t.2∈capImage F t.1.1 t.1.2} := by
  let proj : ((P×Baire)×Y)×CapChoices→Baire×CapChoices :=
    fun t=>(t.1.1.2,t.2)
  let W : Set (((P×Baire)×Y)×CapChoices) :=
    {t | F (capRead (proj t))=(t.1.1.1,t.1.2)}
  have hProj : Continuous proj := continuous_fst.fst.snd.prodMk continuous_snd
  have hW : IsClosed W := isClosed_eq (hF.comp (capRead_continuous.comp hProj))
    (continuous_fst.fst.fst.prodMk continuous_fst.snd)
  have e : Prod.fst '' W={t : (P×Baire)×Y | t.2∈capImage F t.1.1 t.1.2} := by
    ext ⟨⟨p,a⟩,y⟩
    constructor
    · rintro ⟨⟨_,c⟩,h,rfl⟩
      exact ⟨capRead (a,c),(capRead_values _ _).mp ⟨c,rfl⟩,h⟩
    · rintro ⟨b,hb,he⟩
      obtain ⟨c,hc⟩ := (capRead_values _ _).mpr hb
      refine ⟨(((p,a),y),c),?_ ,rfl⟩
      change F (capRead (a,c))=(p,y)
      rw [hc,he]
  rw [← e]
  exact isClosedMap_fst_of_compactSpace W hW

#print axioms capImage_closedGraph
end InvariantsUniversality.CompactRandomChoice

namespace InvariantsUniversality.CompactRandomChoice
open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Classical

def capBox (a : Baire) : Set Baire := {b | ∀ i,b i≤a i}

theorem capBox_compact (a : Baire) : IsCompact (capBox a) := by
  have h : range (fun u : CapChoices=>capRead (a,u))=capBox a :=
    Set.ext fun _ => capRead_values _ _
  rw [← h]
  exact isCompact_range (capRead_continuous.comp (continuous_const.prodMk continuous_id))

variable {P : Type u} {Y : Type v} [TopologicalSpace P] [T2Space P]
  [TopologicalSpace Y] [T2Space Y]

def prefixCapImage (F : Baire→P×Y) (p : P) (a : Baire) (n : ℕ) : Set Y :=
  { y | ∃ b : Baire, (∀ i<n,b i≤a i) ∧ F b=(p,y) }

omit [TopologicalSpace P] [T2Space P] [TopologicalSpace Y] [T2Space Y] in
theorem prefixCapImage_antitone (F : Baire→P×Y) (p : P) (a : Baire) :
    Antitone (prefixCapImage F p a) := by
  intro n m h y
  rintro ⟨b,hb,hF⟩
  exact ⟨b,fun i hi=>hb i (hi.trans_le h),hF⟩

theorem capImage_eq_iInter_prefixCapImage (F : Baire→P×Y) (hF : Continuous F)
    (p : P) (a : Baire) : capImage F p a=⋂ n,prefixCapImage F p a n := by
  ext y
  simp only [mem_iInter]
  constructor
  · rintro ⟨b,hb,hF'⟩ n
    exact ⟨b,fun i _=>hb i,hF'⟩
  · intro hy
    choose b hb hbF using hy
    let c (n : ℕ) : Baire := fun i=>if i<n then b n i else 0
    have hc (n : ℕ) : c n∈capBox a := by
      intro i
      by_cases h : i<n
      · simpa only [c,ite_eq_left h] using hb n i h
      · simp only [c,ite_eq_right h,Nat.zero_le]
    obtain ⟨z,hz,φ,hφ,hzφ⟩ := (capBox_compact a).isSeqCompact hc
    have hbφ : Tendsto (b ∘ φ) atTop (𝓝 z) := by
      apply tendsto_pi_nhds.mpr
      intro i
      have hcoord : Tendsto (fun n=>c (φ n) i) atTop (𝓝 (z i)) := tendsto_pi_nhds.mp hzφ i
      apply hcoord.congr'
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i)] with n hn
      change (if i<φ n then b (φ n) i else 0)=b (φ n) i
      exact ite_eq_left hn
    have h1 := hF.continuousAt.tendsto.comp hbφ
    have h2 : Tendsto (F ∘ b ∘ φ) atTop (𝓝 (p,y)) := by
      convert (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(p,y)) atTop (𝓝 (p,y))) using 1
      funext n
      exact hbF (φ n)
    exact ⟨z,hz,tendsto_nhds_unique h1 h2⟩


omit [T2Space Y] in
theorem prefixCapImage_analytic (F : Baire→P×Y) (hF : Continuous F)
    (p : P) (a : Baire) (n : ℕ) : AnalyticSet (prefixCapImage F p a n) := by
  let C : Set Baire := {b | (F b).1=p} ∩ ⋂ i : Fin n,{b | b i.val≤a i.val}
  have hC : IsClosed C := (isClosed_eq (continuous_fst.comp hF) continuous_const).inter
    (isClosed_iInter fun i=>isClosed_le (continuous_apply i.val) continuous_const)
  have e : (Prod.snd ∘ F) '' C=prefixCapImage F p a n := by
    ext y
    constructor
    · rintro ⟨b,⟨hF1,hFin⟩,rfl⟩
      exact ⟨b,fun i hi=>mem_iInter.mp hFin ⟨i,hi⟩,Prod.ext hF1 rfl⟩
    · rintro ⟨b,hb,hEq⟩
      exact ⟨b,⟨congrArg Prod.fst hEq,mem_iInter.mpr (fun i=>hb i.val i.isLt)⟩,
        congrArg Prod.snd hEq⟩
  rw [← e]
  exact hC.analyticSet.image_of_continuous (continuous_snd.comp hF)

omit [TopologicalSpace P] [T2Space P] [TopologicalSpace Y] [T2Space Y] in
theorem prefixCapImage_update_mono (F : Baire→P×Y) (p : P) (a : Baire) (n : ℕ) :
    Monotone (fun k=>prefixCapImage F p (Function.update a n k) (n+1)) := by
  intro k l hk y
  rintro ⟨b,hb,hF⟩
  refine ⟨b,fun i hi=>?_ ,hF⟩
  by_cases h : i=n
  · subst i
    simpa only [Function.update_self] using
      (show b n≤k from by simpa only [Function.update_self] using hb n hi).trans hk
  · simpa only [Function.update_of_ne h] using hb i hi

omit [TopologicalSpace P] [T2Space P] [TopologicalSpace Y] [T2Space Y] in
theorem prefixCapImage_update_union (F : Baire→P×Y) (p : P) (a : Baire) (n : ℕ) :
    (⋃ k,prefixCapImage F p (Function.update a n k) (n+1))=prefixCapImage F p a n := by
  ext y
  constructor
  · rintro hy
    obtain ⟨k,b,hb,hF⟩ := mem_iUnion.mp hy
    exact ⟨b,fun i hi=>by simpa only [Function.update_of_ne (ne_of_lt hi)] using hb i (hi.trans (Nat.lt_succ_self _)),hF⟩
  · rintro ⟨b,hb,hF⟩
    refine mem_iUnion.mpr ⟨b n,b,?_ ,hF⟩
    intro i hi
    by_cases h : i=n
    · subst i
      rw [Function.update_self]
    · rw [Function.update_of_ne h]
      exact hb i (by omega)

#print axioms prefixCapImage_analytic
#print axioms capImage_eq_iInter_prefixCapImage
end InvariantsUniversality.CompactRandomChoice

namespace InvariantsUniversality.CompactRandomChoice
open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Classical ENNReal

variable {P : Type u} {Y : Type v} [TopologicalSpace P] [T2Space P]
  [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- Actual closed analytic witnesses can be cut to one digit-bounded
compact region of arbitrarily close section mass. No canonical witness
selection and no single cap uniform in the law are asserted. -/
theorem capImage_above (F : Baire→P×Y) (hF : Continuous F)
    (p : P) (μ : Measure Y) [IsFiniteMeasure μ] (a : ℝ≥0∞)
    (h : a<μ {y | (p,y)∈range F}) :
    ∃ q : Baire, a<μ (capImage F p q) := by
  obtain ⟨r,har,hr⟩ := exists_between h
  have hnext (n : ℕ) (q : Baire) (hq : r<μ (prefixCapImage F p q n)) :
      ∃ k, r<μ (prefixCapImage F p (Function.update q n k) (n+1)) := by
    have t := tendsto_measure_iUnion_atTop (μ:=μ) (prefixCapImage_update_mono F p q n)
    rw [prefixCapImage_update_union] at t
    exact (t.eventually (Ioi_mem_nhds hq)).exists
  let init : Baire := fun _=>0
  let step (n : ℕ) (q : Baire) : Baire :=
    Function.update q n (if h : r<μ (prefixCapImage F p q n) then Nat.find (hnext n q h) else 0)
  let g : ℕ→Baire := Nat.rec init step
  have hStart : prefixCapImage F p init 0={y | (p,y)∈range F} := by
    ext y
    constructor
    · rintro ⟨b,_,hb⟩
      exact ⟨b,hb⟩
    · rintro ⟨b,hb⟩
      exact ⟨b,fun _ hi=>False.elim (Nat.not_lt_zero _ hi),hb⟩
  have hG (n : ℕ) : r<μ (prefixCapImage F p (g n) n) := by
    induction n with
    | zero =>
      change r<μ (prefixCapImage F p init 0)
      rwa [hStart]
    | succ n ih =>
      change r<μ (prefixCapImage F p (step n (g n)) (n+1))
      simpa only [step,dite_eq_left ih] using Nat.find_spec (hnext n (g n) ih)
  let q : Baire := fun i=>g (i+1) i
  have hAgree (n i : ℕ) (hi : i<n) : g n i=q i := by
    induction n with
    | zero=>omega
    | succ n ih =>
      by_cases h : i=n
      · subst i
        rfl
      · change step n (g n) i=q i
        unfold step
        rw [Function.update_of_ne h]
        exact ih (by omega)
  have hE (n : ℕ) : prefixCapImage F p (g n) n=prefixCapImage F p q n := by
    ext y
    constructor
    · rintro ⟨b,hb,he⟩
      exact ⟨b,fun i hi=>hAgree n i hi ▸ hb i hi,he⟩
    · rintro ⟨b,hb,he⟩
      exact ⟨b,fun i hi=>(hAgree n i hi).symm ▸ hb i hi,he⟩
  have hN (n : ℕ) : NullMeasurableSet (prefixCapImage F p q n) μ :=
    InvariantsUniversality.Transport.SharpRepair.analytic_nullMeasurableSet μ
      (prefixCapImage_analytic F hF p q n)
  have hCut : r≤μ (capImage F p q) := by
    rw [capImage_eq_iInter_prefixCapImage F hF p q,
      (prefixCapImage_antitone F p q).measure_iInter hN ⟨0,measure_ne_top _ _⟩]
    exact le_iInf fun n => by rw [← hE n]; exact (hG n).le
  exact ⟨q,har.trans_le hCut⟩

#print axioms capImage_above
end InvariantsUniversality.CompactRandomChoice

namespace InvariantsUniversality.CompactRandomChoice
open Set Function Topology TopologicalSpace Filter MeasureTheory
open InvariantsUniversality.Transport.SeparateAccuracies
open scoped Classical ENNReal

noncomputable section
variable {P : Type u} {Y : Type v} {Q : Type w}
  [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace Q] [PolishSpace Q] [MeasurableSpace Q] [BorelSpace Q]

def capCompact (F : Baire→P×Y) (hF : Continuous F) (q : P×Baire) : Compacts Y :=
  ⟨capImage F q.1 q.2,((capImage_closedGraph F hF).preimage
    (continuous_const.prodMk (continuous_id : Continuous (id : Y→Y)))).isCompact⟩

omit [MeasurableSpace P] [BorelSpace P] [MeasurableSpace Y] [BorelSpace Y] in
theorem capCompact_graph (F : Baire→P×Y) (hF : Continuous F) :
    IsClosed {s : (P×Baire)×Y | s.2∈(capCompact F hF s.1 : Set Y)} :=
  capImage_closedGraph F hF

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem capCompact_borel (F : Baire→P×Y) (hF : Continuous F) :
    @Measurable (P×Baire) (Compacts Y) _ (borel _) (capCompact F hF) :=
  compactFamily_measurable_of_isClosed_graph _ (capCompact_graph F hF)

/-- Analytic witness sections of a continuously read law have analytic strict
mass superlevels, with a single compact finite-cap witness. -/
theorem analytic_section_mass_gt
    (H : Set (P×Y)) (hH : AnalyticSet H) (ν : Q→ProbabilityMeasure Y) (hν : Continuous ν)
    (a : ℝ≥0∞) :
    AnalyticSet {t : P×Q | a<(ν t.2 : Measure Y) {y | (t.1,y)∈H}} := by
  rw [AnalyticSet] at hH
  rcases hH with he | ⟨F,hF,rfl⟩
  · simp only [he,mem_empty_iff_false,ofPred_false,measure_empty,not_lt_zero]
    exact analyticSet_empty
  · let : MeasurableSpace (Compacts Y) := borel _
    let : BorelSpace (Compacts Y) := ⟨rfl⟩
    let : MeasurableSpace (ProbabilityMeasure Y) := borel _
    let : BorelSpace (ProbabilityMeasure Y) := ⟨rfl⟩
    let W : Set ((P×Q)×Baire) := {s | a<(ν s.1.2 : Measure Y) (capImage F s.1.1 s.2)}
    have hC : Measurable (fun s : (P×Q)×Baire => capCompact F hF (s.1.1,s.2)) :=
      (capCompact_borel F hF).comp (measurable_fst.fst.prodMk measurable_snd)
    have hνb : Measurable (fun s : (P×Q)×Baire=>ν s.1.2) :=
      hν.measurable.comp measurable_fst.snd
    have hM : Measurable (fun s : (P×Q)×Baire => (ν s.1.2 : Measure Y) (capImage F s.1.1 s.2)) := by
      have v := (moving_compact_mass_usc (W:=Y)).measurable.comp (hνb.prodMk hC)
      have v' := v.ennreal_ofReal
      simpa only [Function.comp_apply,Prod.fst,Prod.snd,capCompact,Compacts.coe_mk,measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)] using v'
    have hB : MeasurableSet W := measurableSet_lt measurable_const hM
    have e : Prod.fst '' W={t : P×Q | a<(ν t.2 : Measure Y) {y | (t.1,y)∈range F}} := by
      ext t
      constructor
      · rintro ⟨⟨t,b⟩,hb,rfl⟩
        have hs : capImage F t.1 b ⊆ {y | (t.1,y)∈range F} := by
          rintro y ⟨w,_,hw⟩
          exact ⟨w,hw⟩
        exact hb.trans_le (measure_mono hs)
      · intro ht
        obtain ⟨b,hb⟩ := capImage_above F hF t.1 (ν t.2 : Measure Y) a ht
        exact ⟨(t,b),hb,rfl⟩
    rw [← e]
    exact hB.analyticSet.image_of_continuous continuous_fst


theorem analytic_section_mass_ge_pos
    (H : Set (P×Y)) (hH : AnalyticSet H) (ν : Q→ProbabilityMeasure Y) (hν : Continuous ν)
    (a : ℝ) (ha : 0<a) :
    AnalyticSet {t : P×Q | ENNReal.ofReal a≤(ν t.2 : Measure Y) {y | (t.1,y)∈H}} := by
  let I := {r : ℚ // 0≤(r : ℝ) ∧ (r : ℝ)<a}
  let : Nonempty I := ⟨⟨0,by simpa using ha⟩⟩
  let S (r : I) : Set (P×Q) :=
    {t | ENNReal.ofReal (r.val : ℝ)<(ν t.2 : Measure Y) {y | (t.1,y)∈H}}
  have e : {t : P×Q | ENNReal.ofReal a≤(ν t.2 : Measure Y) {y | (t.1,y)∈H}}=⋂ r,S r := by
    ext t
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro h r
      exact ((ENNReal.ofReal_lt_ofReal_iff ha).2 r.property.2).trans_le h
    · intro h
      by_contra! hn
      let z := (ν t.2 : Measure Y) {y | (t.1,y)∈H}
      have hz : z≠∞ := measure_ne_top _ _
      have hza : z.toReal<a := by
        have hh := (ENNReal.toReal_lt_toReal hz ENNReal.ofReal_ne_top).2 hn
        rwa [ENNReal.toReal_ofReal ha.le] at hh
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hza
      have hr0 : 0≤(r : ℝ) := ENNReal.toReal_nonneg.trans hr.le
      have bad : ENNReal.ofReal (r : ℝ)<z := h ⟨r,hr0,hr'⟩
      have bad' := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hz).2 bad
      rw [ENNReal.toReal_ofReal hr0] at bad'
      exact (not_lt_of_ge hr.le) bad'
  rw [e]
  exact AnalyticSet.iInter fun r=>analytic_section_mass_gt H hH ν hν (ENNReal.ofReal (r.val : ℝ))

#print axioms analytic_section_mass_ge_pos

#print axioms analytic_section_mass_gt
end
end InvariantsUniversality.CompactRandomChoice


namespace InvariantsUniversality.CompactRandomChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory BoundedContinuousFunction
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.SeparateAccuracies
open scoped Classical ENNReal NNReal

noncomputable section
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MetricSpace Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def kernelLaw (K : Kernel X Y) [IsMarkovKernel K] (x : X) : ProbabilityMeasure Y :=
  ⟨K x, inferInstance⟩

omit [CompactSpace Y] in
theorem lawTopology_eq :
    (inferInstance : TopologicalSpace (ProbabilityMeasure Y)) =
      ⨅ f : Y→ᵇ ℝ≥0, TopologicalSpace.induced
        (fun μ : ProbabilityMeasure Y => (∫⁻ y, (f y : ℝ≥0∞) ∂(μ : Measure Y)).toNNReal)
        inferInstance := by
  change TopologicalSpace.induced ProbabilityMeasure.toFiniteMeasure
    (TopologicalSpace.induced FiniteMeasure.toWeakDualBCNN
      (TopologicalSpace.induced (fun (g : WeakDual ℝ≥0 (Y→ᵇ ℝ≥0)) (f : Y→ᵇ ℝ≥0)=>g f)
        Pi.topologicalSpace)) = _
  simp only [Pi.topologicalSpace, induced_iInf, induced_compose]
  rfl

theorem kernelLaw_borel (K : Kernel X Y) [IsMarkovKernel K] :
    @Measurable X (ProbabilityMeasure Y) _ (borel _) (kernelLaw K) := by
  let : MetricSpace (ProbabilityMeasure Y) := TopologicalSpace.metrizableSpaceMetric _
  let T (f : Y→ᵇ ℝ≥0) : TopologicalSpace (ProbabilityMeasure Y) :=
    TopologicalSpace.induced
      (fun μ : ProbabilityMeasure Y => (∫⁻ y, (f y : ℝ≥0∞) ∂(μ : Measure Y)).toNNReal)
      inferInstance
  have hTop : (inferInstance : TopologicalSpace (ProbabilityMeasure Y)) =
      TopologicalSpace.generateFrom (⋃ f, {s | IsOpen[T f] s}) :=
    lawTopology_eq.trans (generateFrom_iUnion_isOpen T).symm
  rw [borel_eq_generateFrom_of_subbasis hTop]
  apply measurable_generateFrom
  rintro S hS
  obtain ⟨f,V,hV,rfl⟩ := mem_iUnion.mp hS
  exact (((f.continuous.measurable.coe_nnreal_ennreal).lintegral_kernel (κ:=K)).ennreal_toNNReal)
    hV.measurableSet

def lawKernel (f : X→ProbabilityMeasure Y)
    (hf : @Measurable X (ProbabilityMeasure Y) _ (borel _) f) : Kernel X Y :=
  ⟨fun x => (f x : Measure Y), Measure.measurable_of_measurable_coe _ (fun _ h =>
    (measurable_probability_eval h).comp hf)⟩

instance lawKernel_markov (f : X→ProbabilityMeasure Y)
    (hf : @Measurable X (ProbabilityMeasure Y) _ (borel _) f) :
    IsMarkovKernel (lawKernel f hf) where
  isProbabilityMeasure x := inferInstanceAs (IsProbabilityMeasure (f x : Measure Y))

omit [CompactSpace Y] in
theorem lawKernel_at (f : X→ProbabilityMeasure Y)
    (hf : @Measurable X (ProbabilityMeasure Y) _ (borel _) f) (x : X) :
    lawKernel f hf x=(f x : Measure Y) := rfl

def HasInvariantRandomChoice (E : Setoid X) (S : Set (X×Y)) : Prop :=
  ∃ K : Kernel X Y, IsMarkovKernel K ∧ (∀ x y,E x y→K x=K y) ∧
    ∀ x,K x (JointSection S x)=1

omit [MetricSpace Y] [CompactSpace Y] [BorelSpace Y] in
theorem positiveKernel_yields_supported
    (E : Setoid X) {S : Set (X×Y)} (hS : MeasurableSet S)
    (hI : ∀ x y,E x y→JointSection S x=JointSection S y)
    (K : Kernel X Y) [IsMarkovKernel K] (hK : ∀ x y,E x y→K x=K y)
    (hPos : ∀ x,0<K x (JointSection S x)) (μ : Measure Y) [IsProbabilityMeasure μ] :
    HasInvariantRandomChoice E S := by
  let T := controlledSuccessKernel S hS K
  let : IsFiniteKernel T := controlledSuccessKernel_finite S hS K
  have hTI (x y : X) (h : E x y) : T x=T y :=
    controlledSuccessKernel_congr S hS K (hK x y h) (hI x y h)
  have hReading (x : X) : T x (JointSection S x)=T x univ := by
    rw [show T x=(normalizedWitness K x).restrict (JointSection S x) from controlledSuccessKernel_at S hS K x,
      Measure.restrict_apply (measurable_jointSection hS x),Measure.restrict_apply MeasurableSet.univ,
      inter_self,univ_inter]
  have hNotZero (x : X) : T x univ≠0 := by
    rw [show T x=(normalizedWitness K x).restrict (JointSection S x) from controlledSuccessKernel_at S hS K x,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,normalizedWitness_at,Measure.smul_apply,smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,measure_ne_top _ _⟩))
      (hPos x).ne'
  refine ⟨normalizeOr T μ,inferInstance,?_,?_⟩
  · intro x y h
    rw [normalizeOr_at,normalizeOr_at,hTI x y h]
  · intro x
    rw [normalizeOr_at,ite_eq_right (hNotZero x),Measure.smul_apply,smul_eq_mul,hReading,
      ENNReal.inv_mul_cancel (hNotZero x) (measure_ne_top _ _)]

#print axioms kernelLaw_borel
#print axioms positiveKernel_yields_supported
end
end InvariantsUniversality.CompactRandomChoice
namespace InvariantsUniversality.CompactRandomChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open InvariantsUniversality.Transport.SeparateAccuracies
open InvariantsUniversality.Transport.AnalyticQuota
open InvariantsUniversality.HKLColoring (graphOf)
open scoped Classical ENNReal
noncomputable section

abbrev Cantor := ℕ→Bool
abbrev AnswerBaire := ℕ→ℕ

def readBinary (b : AnswerBaire) : Cantor := fun i=>decide (b i=1)
def writeBinary (b : Cantor) : AnswerBaire := fun i=>if b i then 1 else 0

theorem readBinary_continuous : Continuous readBinary :=
  continuous_pi fun _ => (continuous_of_discreteTopology (f:=fun n : ℕ=>decide (n=1))).comp (continuous_apply _)
theorem writeBinary_continuous : Continuous writeBinary :=
  continuous_pi fun _ => (continuous_of_discreteTopology (f:=fun b : Bool=>if b then (1:ℕ) else 0)).comp
    (continuous_apply _)

theorem read_write_binary : LeftInverse readBinary writeBinary := by
  intro b
  funext i
  cases h : b i <;> simp [readBinary,writeBinary,h]

def binaryCompact : Compacts AnswerBaire :=
  ⟨range writeBinary,isCompact_range writeBinary_continuous⟩

structure CompactAnswerCodes (D : Type u) [TopologicalSpace D] where
  read : AnswerBaire→D
  hRead : Continuous read
  write : D→AnswerBaire
  hWrite : @Measurable D AnswerBaire (borel _) _ write
  written : ∀ d,write d∈(binaryCompact : Set AnswerBaire)
  hRound : LeftInverse read write

theorem compact_answer_codes (D : Type u) [Nonempty D] [MetricSpace D] [CompactSpace D] :
    Nonempty (CompactAnswerCodes D) := by
  let : MeasurableSpace D := borel _
  let : BorelSpace D := ⟨rfl⟩
  let : MetricSpace Cantor := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨f,hf,hs⟩ := exists_nat_bool_continuous_surjective_of_compact D
  let C (d : D) : Compacts Cantor := ⟨{b | f b=d},(isClosed_eq hf continuous_const).isCompact⟩
  have hCGraph : IsClosed {q : D×Cantor | q.2∈(C q.1 : Set Cantor)} :=
    isClosed_eq (hf.comp continuous_snd) continuous_fst
  have hC := compactFamily_measurable_of_isClosed_graph C hCGraph
  let E : Setoid D := Setoid.ker id
  have hE : MeasurableSet (graphOf E) := (isClosed_eq continuous_fst continuous_snd).measurableSet
  obtain ⟨g,hg,_,hCG⟩ := (finite_tests_on_standard_borel_quotient E hE
    (fun _=>C) (fun _=>univ) (fun _=>hC) (fun _=>MeasurableSet.univ)).mpr (by
      intro x n v hv
      obtain ⟨b,hb⟩ := hs x
      refine ⟨b,mem_iInter.mpr fun i=>?_⟩
      change f b=(v i).2
      exact hb.trans (hv i).1)
  exact ⟨⟨f ∘ readBinary,hf.comp readBinary_continuous,writeBinary ∘ g,
    writeBinary_continuous.measurable.comp hg,fun d=>mem_range_self (g d),
    fun d=>by rw [Function.comp_apply,Function.comp_apply,read_write_binary]; exact hCG 0 d trivial⟩⟩

#print axioms compact_answer_codes
end
end InvariantsUniversality.CompactRandomChoice
namespace InvariantsUniversality.CompactRandomChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open InvariantsUniversality.Transport.SeparateAccuracies
open InvariantsUniversality.Transport.SimultaneousImprovement
open scoped Classical ENNReal
noncomputable section
variable {Y : Type u} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def goodLawReads (C : CompactAnswerCodes (ProbabilityMeasure Y)) (S : Set Y) (t : ℝ≥0∞) :
    Set AnswerBaire :=
  {b | b∈(binaryCompact : Set AnswerBaire) ∧ t<(C.read b : Measure Y) S}

theorem goodLawReads_nonempty (C : CompactAnswerCodes (ProbabilityMeasure Y))
    {S : Set Y} (hS : S.Nonempty) {t : ℝ≥0∞} (ht : t<1) :
    (goodLawReads C S t).Nonempty := by
  obtain ⟨y,hy⟩ := hS
  let ν : ProbabilityMeasure Y := ⟨Measure.dirac y,inferInstance⟩
  refine ⟨C.write ν,C.written ν,?_⟩
  rw [C.hRound ν]
  show t<Measure.dirac y S
  rwa [Measure.dirac_apply_of_mem hy]

theorem goodLawReads_isSigmaCompact (C : CompactAnswerCodes (ProbabilityMeasure Y))
    {S : Set Y} (hS : IsSigmaCompact S) (t : ℝ≥0∞) :
    IsSigmaCompact (goodLawReads C S t) := by
  obtain ⟨K,hK,hEq⟩ := hS
  let L := accumulate K
  have hL n : IsCompact (L n) := isCompact_accumulate hK n
  have hLu : (⋃ n,L n)=S := (iUnion_accumulate (s:=K)).trans hEq
  let D (i : ℕ×ℚ) : Set AnswerBaire :=
    if t<ENNReal.ofReal (i.2 : ℝ) then
      (binaryCompact : Set AnswerBaire)∩{b | ENNReal.ofReal (i.2 : ℝ)≤(C.read b : Measure Y) (L i.1)}
    else ∅
  have hD (i : ℕ×ℚ) : IsCompact (D i) := by
    by_cases h : t<ENNReal.ofReal (i.2 : ℝ)
    · rw [show D i=_ from ite_eq_left h]
      apply binaryCompact.isCompact.inter_right
      have usc := (closed_mass_usc (L i.1) (hL _).isClosed).comp C.hRead
      convert usc.isClosed_preimage (ENNReal.ofReal (i.2 : ℝ)).toReal using 1
      ext b
      exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).symm
    · rw [show D i=∅ from ite_eq_right h]
      exact isCompact_empty
  have hDE : goodLawReads C S t=⋃ i,D i := by
    ext b
    constructor
    · rintro ⟨hBits,hμ⟩
      let μ : Measure Y := C.read b
      have hMe := tendsto_measure_iUnion_atTop (μ:=μ) (monotone_accumulate (s:=K))
      rw [show (⋃ n,accumulate K n)=S from hLu] at hMe
      obtain ⟨n,hn⟩ := (hMe.eventually (Ioi_mem_nhds hμ)).exists
      have hFin : μ (L n)≠∞ := measure_ne_top _ _
      have htFin : t≠∞ := ne_top_of_lt hn
      obtain ⟨r,hr0,hr1⟩ := exists_rat_btwn ((ENNReal.toReal_lt_toReal htFin hFin).2 hn)
      have hr : 0≤(r : ℝ) := ENNReal.toReal_nonneg.trans hr0.le
      have h0 : t<ENNReal.ofReal (r : ℝ) := (ENNReal.toReal_lt_toReal htFin ENNReal.ofReal_ne_top).1
        (by rwa [ENNReal.toReal_ofReal hr])
      have h1 : ENNReal.ofReal (r : ℝ)≤μ (L n) :=
        (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hFin).1 (by rw [ENNReal.toReal_ofReal hr]; exact hr1.le)
      refine mem_iUnion.mpr ⟨(n,r),?_⟩
      rw [show D (n,r)=_ from ite_eq_left h0]
      exact ⟨hBits,h1⟩
    · intro hb
      obtain ⟨⟨n,r⟩,hr⟩ := mem_iUnion.mp hb
      by_cases h0 : t<ENNReal.ofReal (r : ℝ)
      · rw [show D (n,r)=_ from ite_eq_left h0] at hr
        refine ⟨hr.1,h0.trans_le (hr.2.trans (measure_mono ?_))⟩
        rw [← hLu]
        exact subset_iUnion L n
      · rw [show D (n,r)=∅ from ite_eq_right h0] at hr
        exact False.elim hr
  rw [hDE]
  exact isSigmaCompact_iUnion_of_isCompact D hD


theorem randomized_iff_goodLawRead {X : Type*} [MeasurableSpace X] [CompactSpace Y]
    (C : CompactAnswerCodes (ProbabilityMeasure Y)) (E : Setoid X)
    (S : Set (X×Y)) (hS : MeasurableSet S)
    (hI : ∀ x y,E x y→JointSection S x=JointSection S y)
    (ν : Measure Y) [IsProbabilityMeasure ν] (t : ℝ≥0∞) (ht : t<1) :
    HasInvariantRandomChoice E S ↔
      ∃ f : X→AnswerBaire, Measurable f ∧ (∀ x y,E x y→f x=f y) ∧
        ∀ x,f x∈goodLawReads C (JointSection S x) t := by
  let : MeasurableSpace (ProbabilityMeasure Y) := borel _
  let : BorelSpace (ProbabilityMeasure Y) := ⟨rfl⟩
  constructor
  · rintro ⟨K,hM,hK,hC⟩
    let : IsMarkovKernel K := hM
    refine ⟨C.write ∘ kernelLaw K,C.hWrite.comp (kernelLaw_borel K),
      fun x y h=>congrArg C.write (Subtype.ext (hK x y h)),?_⟩
    intro x
    refine ⟨C.written _,?_⟩
    change t<(C.read (C.write (kernelLaw K x)) : Measure Y) (JointSection S x)
    rw [C.hRound]
    change t<K x (JointSection S x)
    rwa [hC x]
  · rintro ⟨f,hf,hE,hF⟩
    let K := lawKernel (C.read ∘ f) (C.hRead.measurable.comp hf)
    apply positiveKernel_yields_supported E hS hI K (fun x y e=>?_ ) (fun x=>?_) ν
    · rw [show K x= (C.read (f x) : Measure Y) from rfl,
      show K y=(C.read (f y) : Measure Y) from rfl,hE x y e]
    · exact zero_le.trans_lt (hF x).2

#print axioms randomized_iff_goodLawRead

#print axioms goodLawReads_nonempty
#print axioms goodLawReads_isSigmaCompact
end
end InvariantsUniversality.CompactRandomChoice

namespace InvariantsUniversality.CompactRandomChoice
open Set Function MeasureTheory TopologicalSpace InvariantsUniversality.Transport.Quotas
open scoped Classical BigOperators
noncomputable section
variable {J : Type u}

theorem rational_quota_repeated_indices (r : J→₀ ℚ) (hr : ∀ j,0≤r j) (hMass : quotaMass r=1) :
    ∃ n : ℕ, 0<n ∧ ∃ f : Fin n→J, ∀ U : J→ℝ,
      (∑ i, U (f i))/(n:ℝ)=quotaWeight r U := by
  let T := ↥r.support
  let D : ℕ := ∏ j : T,(r j.val).den
  have hD : 0<D := Finset.prod_pos (fun j _=>(r j.val).pos)
  have hDiv (j : T) : (r j.val).den∣D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  choose k hk using hDiv
  let m (j : T) : ℕ := (r j.val).num.toNat * k j
  have hm (j : T) : (m j : ℚ)=(D:ℚ)*r j.val := by
    have hn : (r j.val).num≥0 := Rat.num_nonneg.mpr (hr j.val)
    have hnum : (((r j.val).num.toNat : ℕ) : ℚ)=((r j.val).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hn
    have hnz : ((r j.val).den:ℚ)≠0 := Nat.cast_ne_zero.mpr (r j.val).den_ne_zero
    have hK : (D:ℚ)=((r j.val).den:ℚ)*(k j:ℚ) := by exact_mod_cast hk j
    calc
      _ = ((r j.val).num : ℚ)*(k j:ℚ) := by
        change (((r j.val).num.toNat * k j : ℕ) : ℚ)=_
        rw [Nat.cast_mul,hnum]
      _ = (D:ℚ)*(((r j.val).num : ℚ)/((r j.val).den:ℚ)) := by rw [hK]; field_simp
      _ = _ := by rw [Rat.num_div_den]
  have hMassT : (∑ j : T,r j.val)=1 := by
    rw [← hMass,quotaMass,Finsupp.sum]
    exact Finset.sum_attach r.support (fun j=>r j)
  have hCountRat : ((∑ j : T,m j : ℕ):ℚ)=(D:ℚ) := by
    simp_rw [Nat.cast_sum,hm,← Finset.mul_sum,hMassT,mul_one]
  have hCount : (∑ j : T,m j)=D := by exact_mod_cast hCountRat
  let I := Σ j : T, Fin (m j)
  let n := Fintype.card I
  have hn : n=D := by simp only [n,I,Fintype.card_sigma,Fintype.card_fin,hCount]
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  refine ⟨n,hn ▸ hD,fun i=>(e i).1.val,fun U=>?_⟩
  have hU : (∑ i : Fin n,U (e i).1.val)=∑ j : T,(m j : ℝ)*U j.val := by
    rw [Fintype.sum_equiv e _ (fun q : I=>U q.1.val) (fun _=>rfl)]
    change (∑ q : Σ j : T, Fin (m j), U q.1.val) = _
    rw [Fintype.sum_sigma' (f:=fun (j : T) (_ : Fin (m j))=>U j.val)]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hmr (j : T) : (m j : ℝ)=(D:ℝ)*(r j.val : ℝ) := by exact_mod_cast hm j
  have hsum : (∑ j : T,(r j.val : ℝ)*U j.val)=quotaWeight r U := by
    rw [quotaWeight,Finsupp.sum]
    simp only [Rat.smul_def]
    exact Finset.sum_attach r.support (fun j=>(r j:ℝ)*U j)
  have hReal : (D:ℝ)≠0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [hU,hn,← hsum]
  simp_rw [hmr,mul_assoc,← Finset.mul_sum]
  exact mul_div_cancel_left₀ _ hReal


open InvariantsUniversality.Transport.SeparateAccuracies
open InvariantsUniversality.MeasureGeometry.OddsSubgroups (prob_mix_measureReal_general)
open scoped ENNReal

/-- The literal repeated-packet test for Kelley's intersection number:
each finite nonempty list, repetitions permitted, has a point with the
asserted fraction of actual compact memberships. -/
def KelleyAtLeast {Y : Type*} [TopologicalSpace Y] (F : J→Compacts Y) (a : ℝ) : Prop :=
  ∀ (n : ℕ), 0<n → ∀ s : Fin n→J, ∃ y : Y,
    a≤(∑ i, (F (s i) : Set Y).indicator (fun _=>(1:ℝ)) y)/(n:ℝ)

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]

theorem kelley_iff_probability (F : J→Compacts Y) (a : ℝ) :
    KelleyAtLeast F a ↔
      ∃ μ : ProbabilityMeasure Y,∀ j,a≤(μ : Measure Y).real (F j) := by
  let : Nonempty (ProbabilityMeasure Y) := ⟨⟨Measure.dirac (Classical.choice ‹Nonempty Y›),inferInstance⟩⟩
  let g (j : J) (μ : ProbabilityMeasure Y) := (μ : Measure Y).real (F j)
  have hg (j : J) : UpperSemicontinuous (g j) := closed_mass_usc _ (F j).isCompact.isClosed
  have hmix : JointQuotaMix g := by
    intro μ ν b c hb hc hbc
    obtain ⟨ρ,hρ⟩ := prob_mix_measureReal_general μ ν b c hb hc hbc
    exact ⟨ρ,fun j=>(hρ (F j)).symm.le⟩
  constructor
  · intro h
    apply (compact_quotas_iff_rational_probability_tests g (fun _=>a) hg hmix).2
    intro r hr hM
    obtain ⟨n,hn,s,hRepeat⟩ := rational_quota_repeated_indices r hr hM
    obtain ⟨y,hy⟩ := h n hn s
    let d : ProbabilityMeasure Y := ⟨Measure.dirac y,inferInstance⟩
    have hId (j : J) : g j d=(F j : Set Y).indicator (fun _=>(1:ℝ)) y := by
      change (Measure.dirac y).real (F j) = _
      rw [measureReal_def, Measure.dirac_apply' _ (F j).isCompact.isClosed.measurableSet]
      by_cases h : y∈(F j : Set Y) <;> simp [h]
    have hA : quotaWeight r (fun _=>a)=a := by
      rw [← hRepeat]
      have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ hn']
    refine ⟨d,?_⟩
    rw [hA,← hRepeat]
    simpa only [hId] using hy
  · rintro ⟨μ,hμ⟩ n hn s
    let L (y : Y) := ∑ i, (F (s i) : Set Y).indicator (fun _=>(1:ℝ)) y
    have usc : UpperSemicontinuous L :=
      upperSemicontinuous_sum (fun i _=>(F (s i)).isCompact.isClosed.upperSemicontinuous_indicator zero_le_one)
    obtain ⟨z,hz,hzMax⟩ := quotaSupport_attained L usc
    have hInt (i : Fin n) : Integrable ((F (s i) : Set Y).indicator (fun _=>(1:ℝ))) (μ : Measure Y) :=
      (integrable_const (1:ℝ)).indicator (F (s i)).isCompact.isClosed.measurableSet
    have hL : Integrable L (μ : Measure Y) := integrable_finsetSum _ (fun i _=>hInt i)
    refine ⟨z,(le_div_iff₀ (Nat.cast_pos.mpr hn)).2 ?_⟩
    change a*(n:ℝ)≤L z
    calc
      a*(n:ℝ) = ∑ _ : Fin n,a := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ i : Fin n,(μ : Measure Y).real (F (s i)) := Finset.sum_le_sum (fun i _=>hμ (s i))
      _ = ∫ y,L y ∂(μ : Measure Y) := by
        rw [show L=(fun y=>∑ i : Fin n,(F (s i) : Set Y).indicator (fun _=>(1:ℝ)) y) from rfl,
          integral_finsetSum _ (fun i _=>hInt i)]
        exact Finset.sum_congr rfl (fun i _=>(integral_indicator_one (F (s i)).isCompact.isClosed.measurableSet).symm)
      _ ≤ ∫ _ : Y,L z ∂(μ : Measure Y) := integral_mono hL (integrable_const _) (fun y=>(hzMax y).trans_eq hz.symm)
      _ = L z := by simp

#print axioms kelley_iff_probability
#print axioms rational_quota_repeated_indices
end
end InvariantsUniversality.CompactRandomChoice

namespace InvariantsUniversality.CompactRandomChoice
open Set Function Topology TopologicalSpace MeasureTheory ProbabilityTheory
open InvariantsUniversality.HKLColoring (graphOf)
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.SeparateAccuracies
open scoped Classical ENNReal

noncomputable section
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MetricSpace Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]

def KelleyCover {Y' : Type*} [TopologicalSpace Y'] (E : Setoid X) (K : ℕ→X→Compacts Y') (a : ℝ) : Prop :=
  ∃ j : ℕ→ℕ, ∃ B : ℕ→Set X, (∀ n,MeasurableSet (B n)) ∧ (∀ x,∃ n,x∈B n) ∧
    ∀ k x, KelleyAtLeast (fun y : {y : X // E x y ∧ y∈B k}=>K (j k) y.val) a

def allPhysicalLaws (Y : Type*) [MeasurableSpace Y] : Set (Measure Y) :=
  range (fun μ : ProbabilityMeasure Y=>(μ : Measure Y))

omit [MetricSpace Y] [CompactSpace Y] [BorelSpace Y] [Nonempty Y] in
theorem allPhysicalLaws_iff (μ : Measure Y) : μ∈allPhysicalLaws Y ↔ IsProbabilityMeasure μ := by
  constructor
  · rintro ⟨q,rfl⟩
    infer_instance
  · intro h
    exact ⟨⟨μ,h⟩,rfl⟩

omit [MetricSpace Y] [CompactSpace Y] [BorelSpace Y] [Nonempty Y] in
theorem real_ofReal_threshold {μ : Measure Y} [IsFiniteMeasure μ] {s : Set Y} {a : ℝ} (ha : 0≤a) :
    ENNReal.ofReal a≤μ s ↔ a≤μ.real s := by
  rw [← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _),
    ENNReal.toReal_ofReal ha,← measureReal_def]

theorem kelleyCover_iff_compactCover (E : Setoid X) (K : ℕ→X→Compacts Y)
    (a : ℝ) (ha : 0≤a) :
    KelleyCover E K a ↔ CompactColumnCover E K (allPhysicalLaws Y) (ENNReal.ofReal a) := by
  constructor
  · rintro ⟨j,B,hB,hCover,hK⟩
    refine ⟨j,B,hB,hCover,fun k x n l hl=>?_⟩
    obtain ⟨μ,hμ⟩ := (kelley_iff_probability _ a).1 (hK k x)
    exact ⟨(μ : Measure Y),mem_range_self μ,fun i=>
      (real_ofReal_threshold ha).2 (hμ ⟨l i,hl i⟩)⟩
  · rintro ⟨j,B,hB,hCover,hK⟩
    refine ⟨j,B,hB,hCover,fun k x n hn l=>?_⟩
    obtain ⟨μ,hμ,hl⟩ := hK k x n (fun i=>(l i).val) (fun i=>(l i).prop)
    let q : ProbabilityMeasure Y := ⟨μ,(allPhysicalLaws_iff μ).1 hμ⟩
    have hT : KelleyAtLeast (fun i : Fin n=>K (j k) (l i).val) a :=
      (kelley_iff_probability _ a).2 ⟨q,fun i=>(real_ofReal_threshold ha).1 (hl i)⟩
    exact hT n hn id

theorem fractionalCover_iff_randomized [StandardBorelSpace X]
    (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (S : Set (X×Y)) (hS : MeasurableSet S)
    (hSI : ∀ x y,E x y→JointSection S x=JointSection S y)
    (K : ℕ→X→Compacts Y) (hK : ∀ n,@Measurable X (Compacts Y) _ (borel _) (K n))
    (hMono : ∀ x,Monotone (fun n=>(K n x : Set Y)))
    (hEx : ∀ x,JointSection S x=⋃ j,(K j x : Set Y))
    (a : ℝ) (ha : 0<a) (ha1 : a<1) :
    KelleyCover E K a ↔ HasInvariantRandomChoice E S := by
  let : MetricSpace (ProbabilityMeasure Y) := TopologicalSpace.metrizableSpaceMetric _
  let : MeasurableSpace (ProbabilityMeasure Y) := borel _
  let : BorelSpace (ProbabilityMeasure Y) := ⟨rfl⟩
  let t := ENNReal.ofReal a
  have ht : 0<t := ENNReal.ofReal_pos.mpr ha
  have ht1 : t<1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ha1
  have hp (n : ℕ) (x : X) : (K n x : Set Y)⊆JointSection S x := by
    rw [hEx]
    exact subset_iUnion (fun j=>(K j x : Set Y)) n
  rw [kelleyCover_iff_compactCover E K a ha.le]
  constructor
  · intro h
    obtain ⟨d,hd⟩ := assignment_from_compact_good_cover E hE S hS (fun {_ _} e=>hSI _ _ e)
      K hK hp id continuous_id (allPhysicalLaws Y) rfl t ENNReal.ofReal_ne_top h
    let : IsMarkovKernel d.law := ⟨fun x=>(allPhysicalLaws_iff _).1 (d.valid x)⟩
    exact positiveKernel_yields_supported E hS hSI d.law (fun _ _ e=>d.invariant e)
      (fun x=>ht.trans_le (hd x)) (Measure.dirac (Classical.choice ‹Nonempty Y›))
  · rintro ⟨d,hP,hI,hOk⟩
    let : IsMarkovKernel d := hP
    let c : Assignment E (allPhysicalLaws Y) :=
      ⟨d,fun x=>(allPhysicalLaws_iff _).2 (inferInstanceAs (IsProbabilityMeasure (d x))),fun {_ _} e=>hI _ _ e⟩
    refine compact_good_cover_from_assignment E S K hK hMono hEx (allPhysicalLaws Y)
      (fun μ hm=>?_) t c (fun x=>?_)
    ·
      let : IsProbabilityMeasure μ := (allPhysicalLaws_iff _).1 hm
      exact measure_univ
    · change t<d x (JointSection S x)
      rwa [hOk x]

#print axioms kelleyCover_iff_compactCover
#print axioms fractionalCover_iff_randomized
end
end InvariantsUniversality.CompactRandomChoice

namespace InvariantsUniversality.CompactRandomChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open InvariantsUniversality.HKLColoring (graphOf)
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.SeparateAccuracies
open InvariantsUniversality.Transport.AnalyticQuota
open scoped Classical ENNReal

noncomputable section
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]

def HasInvariantStrictChoice (E : Setoid X) (S : Set (X×Y)) : Prop :=
  ∃ f : X→Y, Measurable f ∧ (∀ x y,E x y→f x=f y) ∧ ∀ x,(x,f x)∈S

omit [MeasurableSpace X] [StandardBorelSpace X] [MetricSpace Y] [CompactSpace Y]
  [BorelSpace Y] [Nonempty Y] in
theorem finite_intersection_nonempty_of_prob_one
    (μ : ProbabilityMeasure Y) (n : ℕ) (S : Fin n→Set Y)
    (hS : ∀ i,MeasurableSet (S i)) (hμ : ∀ i,(μ : Measure Y) (S i)=1) :
    (⋂ i,S i).Nonempty := by
  have A (i : Fin n) : ∀ᵐ y ∂(μ : Measure Y),y∈S i := by
    rw [ae_iff]
    change (μ : Measure Y) (S i)ᶜ=0
    rw [measure_compl (hS i) (measure_ne_top _ _),hμ i,measure_univ,tsub_self]
  obtain ⟨y,hy⟩ := (eventually_countable_forall.mpr A).exists
  exact ⟨y,mem_iInter.mpr hy⟩

theorem fullCover_iff_strict (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (S : Set (X×Y)) (hS : MeasurableSet S)
    (hSI : ∀ x y,E x y→JointSection S x=JointSection S y)
    (K : ℕ→X→Compacts Y) (hK : ∀ n,@Measurable X (Compacts Y) _ (borel _) (K n))
    (hEx : ∀ x,JointSection S x=⋃ j,(K j x : Set Y)) :
    KelleyCover E K 1 ↔ HasInvariantStrictChoice E S := by
  let : MeasurableSpace (Compacts Y) := borel _
  let : BorelSpace (Compacts Y) := ⟨rfl⟩
  constructor
  · rintro ⟨j,B,hB,hCover,hKelley⟩
    have hChoice (k : ℕ) : ∃ f : X→Y, Measurable f ∧ (∀ x y,E x y→f x=f y) ∧
        ∀ x∈B k,f x∈(K (j k) x : Set Y) := by
      obtain ⟨f,hf,hI,hh⟩ := (finite_tests_on_standard_borel_quotient E hE
        (fun _=>K (j k)) (fun _=>B k) (fun _=>hK (j k)) (fun _=>hB k)).mpr (by
          intro x n v hv
          obtain ⟨μ,hμ⟩ := (kelley_iff_probability _ 1).1 (hKelley k x)
          apply finite_intersection_nonempty_of_prob_one μ n _ (fun i=>(K (j k) (v i).2).isCompact.isClosed.measurableSet)
          intro i
          apply le_antisymm
          · simpa only [measure_univ] using measure_mono (μ:=(μ : Measure Y))
              (subset_univ (K (j k) (v i).2 : Set Y))
          · simpa only [ENNReal.ofReal_one] using (real_ofReal_threshold zero_le_one).2 (hμ ⟨(v i).2,hv i⟩))
      exact ⟨f,hf,hI,hh 0⟩
    choose g hg hI hOk using hChoice
    have hExists (x : X) : ∃ k,(x,g k x)∈S := by
      obtain ⟨k,hk⟩ := hCover x
      refine ⟨k,?_⟩
      change g k x∈JointSection S x
      rw [hEx x]
      exact mem_iUnion.mpr ⟨j k,hOk k x hk⟩
    let r (x : X) := Nat.find (hExists x)
    have hr : Measurable r := measurable_find hExists (fun k=>(measurable_id.prodMk (hg k)) hS)
    have hri (x y : X) (hxy : E x y) : r x=r y := by
      apply Nat.find_congr'
      intro k
      change g k x∈JointSection S x ↔ g k y∈JointSection S y
      rw [hSI x y hxy,hI k x y hxy]
    let g' (x : X) := g (r x) x
    have hgP : Measurable (fun p : ℕ×X=>g p.1 p.2) :=
      measurable_from_prod_countable_right (fun k=>hg k)
    have hg' : Measurable g' := hgP.comp (hr.prodMk measurable_id)
    exact ⟨g',hg',fun x y hxy=>by unfold g'; rw [hri x y hxy,hI _ _ _ hxy],
      fun x=>Nat.find_spec (hExists x)⟩
  · rintro ⟨f,hf,hI,hMem⟩
    let B (n : ℕ) := {x : X | f x∈(K n x : Set Y)}
    refine ⟨id,B,?_ ,?_ ,?_⟩
    · intro n
      exact (hf.prodMk (hK n)) compact_incidence_closed.measurableSet
    · intro x
      have h : f x∈JointSection S x := hMem x
      rw [hEx] at h
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact ⟨n,hn⟩
    · intro k x
      let d : ProbabilityMeasure Y := ⟨Measure.dirac (f x),inferInstance⟩
      apply (kelley_iff_probability _ 1).2
      refine ⟨d,fun z=>?_⟩
      have h : f x∈(K k z.val : Set Y) := (hI x z.val z.property.1).symm ▸ z.property.2
      change 1≤(Measure.dirac (f x)).real (K k z.val)
      rw [measureReal_def,Measure.dirac_apply_of_mem h,ENNReal.toReal_one]

#print axioms fullCover_iff_strict
end
end InvariantsUniversality.CompactRandomChoice

namespace InvariantsUniversality.CompactRandomChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open InvariantsUniversality.HKLColoring (graphOf)
open InvariantsUniversality.Transport.SeparateAccuracies
open InvariantsUniversality.Transport.AnalyticQuota
open scoped Classical ENNReal

noncomputable section
variable {Y : Type u} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]

def AtomReadIndex (Y : Type u) [TopologicalSpace Y] [SecondCountableTopology Y] :=
  {a : ℚ // 0<a} × countableBasis Y

def AtomReadLevel (i : AtomReadIndex Y) (μ : ProbabilityMeasure Y) : Set Y :=
  closure i.2.val∩{y | ENNReal.ofReal (i.1.val:ℝ)≤(μ : Measure Y) {y}}

omit [CompactSpace Y] [Nonempty Y] in
theorem atomThreshold_closed (a : ℝ) :
    IsClosed {p : ProbabilityMeasure Y×Y | ENNReal.ofReal a≤(p.1 : Measure Y) {p.2}} := by
  have h := (moving_compact_mass_usc (W:=Y)).comp (continuous_fst.prodMk
    (Compacts.continuous_singleton.comp continuous_snd))
  convert h.isClosed_preimage (ENNReal.ofReal a).toReal using 1
  ext p
  exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).symm

omit [Nonempty Y] in
theorem atomReadLevel_closed (i : AtomReadIndex Y) :
    IsClosed {p : ProbabilityMeasure Y×Y | p.2∈AtomReadLevel i p.1} := by
  exact (isClosed_closure.preimage continuous_snd).inter (atomThreshold_closed (i.1.val:ℝ))

omit [Nonempty Y] in
theorem positive_atom_isolated (μ : ProbabilityMeasure Y) (y : Y) (hy : 0<(μ : Measure Y) {y}) :
    ∃ i : AtomReadIndex Y, AtomReadLevel i μ={y} := by
  have ht : ((μ : Measure Y) {y})≠∞ := measure_ne_top _ _
  have hh : 0<((μ : Measure Y) {y}).toReal := ENNReal.toReal_pos hy.ne' ht
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn hh
  let r := ENNReal.ofReal (a:ℝ)
  have hr : 0<r := ENNReal.ofReal_pos.mpr ha
  have hr' : r≤(μ : Measure Y) {y} :=
    (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ht).1
      (by rw [ENNReal.toReal_ofReal ha.le]; exact ha'.le)
  obtain ⟨U,hUy,hU,hSmall⟩ := ({y} : Set Y).exists_isOpen_lt_of_lt (μ:=(μ : Measure Y)) _
    (ENNReal.lt_add_right ht hr.ne')
  have hyU : y∈U := hUy (mem_singleton y)
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hyU)
  obtain ⟨B,hB,hyB,hSub⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open
    (Metric.mem_ball_self (half_pos hd)) Metric.isOpen_ball
  have hMid : Metric.closedBall y (d/2)⊆Metric.ball y d :=
    fun z hz=>Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hd))
  have hDec : closure B⊆U :=
    (closure_minimal (hSub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall).trans
      (hMid.trans hball)
  refine ⟨(⟨a,by exact_mod_cast ha⟩,⟨B,hB⟩),?_⟩
  ext z
  constructor
  · intro hz
    change z∈closure B ∧ r≤(μ : Measure Y) {z} at hz
    by_contra! he
    have hn : z≠y := he
    have hDis : Disjoint ({y} : Set Y) {z} := Set.disjoint_singleton.mpr hn.symm
    have hBound : (μ : Measure Y) ({y} ∪ {z}) ≤ (μ : Measure Y) U :=
      measure_mono (union_subset hUy (singleton_subset_iff.mpr (hDec hz.1)))
    rw [measure_union hDis (measurableSet_singleton z)] at hBound
    exact (not_le_of_gt hSmall) ((add_le_add le_rfl hz.2).trans hBound)
  · rintro rfl
    exact ⟨subset_closure hyB,hr'⟩

theorem atom_enumeration_borel :
    ∃ g : ℕ→ProbabilityMeasure Y→Y,
      (∀ n,@Measurable (ProbabilityMeasure Y) Y (borel _) _ (g n)) ∧
      ∀ (μ : ProbabilityMeasure Y) (y : Y),0<(μ : Measure Y) {y}→∃ n,g n μ=y := by
  let : MetricSpace (ProbabilityMeasure Y) := TopologicalSpace.metrizableSpaceMetric _
  let : MeasurableSpace (ProbabilityMeasure Y) := borel _
  let : BorelSpace (ProbabilityMeasure Y) := ⟨rfl⟩
  let : MeasurableSpace (Compacts Y) := borel _
  let : BorelSpace (Compacts Y) := ⟨rfl⟩
  let E : Setoid (ProbabilityMeasure Y) := Setoid.ker id
  have hE : MeasurableSet (graphOf E) := (isClosed_eq continuous_fst continuous_snd).measurableSet
  have one (i : AtomReadIndex Y) :
      ∃ f : ProbabilityMeasure Y→Y, Measurable f ∧
        ∀ μ,(AtomReadLevel i μ).Nonempty→f μ∈AtomReadLevel i μ := by
    have hG := atomReadLevel_closed i
    let C (μ : ProbabilityMeasure Y) : Compacts Y :=
      ⟨AtomReadLevel i μ,(hG.preimage (continuous_const.prodMk continuous_id)).isCompact⟩
    let D : Set (ProbabilityMeasure Y) := {μ | (AtomReadLevel i μ).Nonempty}
    have hC : Measurable C := compactFamily_measurable_of_isClosed_graph C hG
    have hD : MeasurableSet D := by
      convert hC (Compacts.isOpen_inter_nonempty_of_isOpen (α:=Y) isOpen_univ).measurableSet using 1
      ext μ
      change (AtomReadLevel i μ).Nonempty ↔ ((AtomReadLevel i μ) ∩ univ).Nonempty
      rw [inter_univ]
    obtain ⟨f,hf,_,hF⟩ := (finite_tests_on_standard_borel_quotient E hE
      (fun _=>C) (fun _=>D) (fun _=>hC) (fun _=>hD)).mpr (by
        intro μ n v hv
        cases n with
        | zero => exact ⟨Classical.choice ‹Nonempty Y›,by simp⟩
        | succ n =>
          have h0 : μ=(v 0).2 := (hv 0).1
          have hd0 : μ∈D := h0.symm ▸ (hv 0).2
          obtain ⟨y,hy⟩ := hd0
          refine ⟨y,mem_iInter.mpr fun j=>?_⟩
          have hJ : μ=(v j).2 := (hv j).1
          change y∈AtomReadLevel i (v j).2
          rw [← hJ]
          exact hy)
    exact ⟨f,hf,hF 0⟩
  choose f hf hF using one
  have hCount : Countable (AtomReadIndex Y) := by
    let : Countable (countableBasis Y) := (countable_countableBasis Y).to_subtype
    unfold AtomReadIndex
    infer_instance
  have hN : Nonempty (AtomReadIndex Y) := by
    let y : Y := Classical.choice ‹Nonempty Y›
    obtain ⟨B,hB,_,_⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open (mem_univ y) isOpen_univ
    exact ⟨⟨⟨1,by norm_num⟩,⟨B,hB⟩⟩⟩
  obtain ⟨e,he⟩ := countable_iff_exists_surjective.mp hCount
  refine ⟨fun n=>f (e n),fun n=>hf (e n),fun μ y hy=>?_⟩
  obtain ⟨i,hi⟩ := positive_atom_isolated μ y hy
  obtain ⟨n,rfl⟩ := he i
  have H : (AtomReadLevel (e n) μ).Nonempty := by rw [hi]; exact singleton_nonempty _
  exact ⟨n,mem_singleton_iff.mp (hi ▸ hF (e n) μ H)⟩

#print axioms atom_enumeration_borel
end
end InvariantsUniversality.CompactRandomChoice

namespace InvariantsUniversality.CompactRandomChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open InvariantsUniversality.Transport.SimultaneousImprovement
open scoped Classical ENNReal
noncomputable section
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MetricSpace Y]
  [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]

def HasInvariantAtomKernel (E : Setoid X) (S : Set (X×Y)) : Prop :=
  ∃ K : Kernel X Y, IsMarkovKernel K ∧ (∀ x y,E x y→K x=K y) ∧
    ∀ x,∃ y,(x,y)∈S ∧ 0<K x {y}

theorem strict_iff_atomKernel (E : Setoid X) (S : Set (X×Y))
    (hS : MeasurableSet S) (hInv : ∀ x y,E x y→JointSection S x=JointSection S y) :
    HasInvariantStrictChoice E S ↔ HasInvariantAtomKernel E S := by
  constructor
  · rintro ⟨f,hf,hi,hfS⟩
    let K := Kernel.deterministic f hf
    refine ⟨K,inferInstance,?_ ,fun x=>⟨f x,hfS x,?_⟩⟩
    · intro x y h
      change Measure.dirac (f x)=Measure.dirac (f y)
      rw [hi x y h]
    · change 0<Measure.dirac (f x) {f x}
      rw [Measure.dirac_apply_of_mem (mem_singleton (f x))]
      exact zero_lt_one
  · rintro ⟨K,hM,hK,hAt⟩
    let : IsMarkovKernel K := hM
    let : MeasurableSpace (ProbabilityMeasure Y) := borel _
    let : BorelSpace (ProbabilityMeasure Y) := ⟨rfl⟩
    obtain ⟨f,hf,hAtRead⟩ := atom_enumeration_borel (Y:=Y)
    let a (n : ℕ) (x : X) := f n (kernelLaw K x)
    have ha (n : ℕ) : Measurable (a n) := (hf n).comp (kernelLaw_borel K)
    have hai (n : ℕ) (x y : X) (h : E x y) : a n x=a n y :=
      congrArg (f n) (Subtype.ext (hK x y h))
    have hEx (x : X) : ∃ n,(x,a n x)∈S := by
      obtain ⟨y,hy,hy'⟩ := hAt x
      obtain ⟨n,hn⟩ := hAtRead (kernelLaw K x) y hy'
      refine ⟨n,?_⟩
      change (x,f n (kernelLaw K x))∈S
      rwa [hn]
    let j (x : X) := Nat.find (hEx x)
    have hj : Measurable j := measurable_find hEx (fun n=>(measurable_id.prodMk (ha n)) hS)
    have hji (x y : X) (h : E x y) : j x=j y := by
      apply Nat.find_congr'
      intro n
      change a n x∈JointSection S x ↔ a n y∈JointSection S y
      rw [hInv x y h,hai n x y h]
    let p (x : X) := a (j x) x
    have hm : Measurable (fun q : ℕ×X=>a q.1 q.2) :=
      measurable_from_prod_countable_right (fun n=>ha n)
    exact ⟨p,hm.comp (hj.prodMk measurable_id),fun x y h=>by unfold p; rw [hji x y h,hai _ _ _ h],
      fun x=>Nat.find_spec (hEx x)⟩

omit [MetricSpace Y] [CompactSpace Y] [BorelSpace Y] [Nonempty Y] in
theorem randomized_countable_yields_atoms (E : Setoid X) (S : Set (X×Y))
    (hC : ∀ x,(JointSection S x).Countable) :
    HasInvariantRandomChoice E S → HasInvariantAtomKernel E S := by
  rintro ⟨K,hM,hK,hS⟩
  refine ⟨K,hM,hK,fun x=>?_⟩
  by_contra! h
  have hx (y : JointSection S x) : K x {y.val}=0 := nonpos_iff_eq_zero.mp (h _ y.prop)
  have he : (⋃ y : JointSection S x,{y.val})=JointSection S x := by ext y; simp
  let : Countable (JointSection S x) := hC x
  have z := measure_iUnion_null (μ:=K x) hx
  rw [he,hS x] at z
  exact one_ne_zero z

#print axioms strict_iff_atomKernel
#print axioms randomized_countable_yields_atoms
end
end InvariantsUniversality.CompactRandomChoice

namespace InvariantsUniversality.CompactRandomChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open InvariantsUniversality.Transport.SimultaneousImprovement
open scoped Classical ENNReal
noncomputable section
variable {X : Type u} {Y : Type v} {Z : Type w}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

def embeddedField (e : Y→Z) (S : Set (X×Y)) : Set (X×Z) :=
  (Prod.map id e) '' S

theorem embeddedField_borel (e : Y→Z) (he : MeasurableEmbedding e)
    (S : Set (X×Y)) (hS : MeasurableSet S) : MeasurableSet (embeddedField e S) :=
  (MeasurableEmbedding.id.prodMap he).measurableSet_image' hS

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] in
theorem embeddedField_section (e : Y→Z) (S : Set (X×Y)) (x : X) :
    JointSection (embeddedField e S) x=e '' (JointSection S x) := by
  ext z
  constructor
  · rintro ⟨⟨x',y⟩,hS,he⟩
    obtain ⟨rfl,hz⟩ := Prod.ext_iff.mp he
    exact ⟨y,hS,hz⟩
  · rintro ⟨y,hY,rfl⟩
    exact ⟨(x,y),hY,rfl⟩

theorem strictChoice_embed_iff [Nonempty Y] (e : Y→Z) (he : MeasurableEmbedding e)
    (E : Setoid X) (S : Set (X×Y)) :
    HasInvariantStrictChoice E (embeddedField e S) ↔ HasInvariantStrictChoice E S := by
  obtain ⟨r,hr,hR⟩ := he.exists_measurable_extend (g:=id) measurable_id (fun _=>inferInstance)
  have hi : LeftInverse r e := fun y=>congrFun hR y
  constructor
  · rintro ⟨f,hf,hF,hS⟩
    refine ⟨r ∘ f,hr.comp hf,fun x y h=>congrArg r (hF x y h),?_⟩
    intro x
    have h := hS x
    change f x∈JointSection (embeddedField e S) x at h
    rw [embeddedField_section] at h
    obtain ⟨y,hy,hh⟩ := h
    change r (f x)∈JointSection S x
    rwa [← hh,hi]
  · rintro ⟨f,hf,hF,hS⟩
    exact ⟨e ∘ f,he.measurable.comp hf,fun x y h=>congrArg e (hF x y h),
      fun x=>⟨(x,f x),hS x,rfl⟩⟩

theorem randomized_embed_iff [Nonempty Y] (e : Y→Z) (he : MeasurableEmbedding e)
    (E : Setoid X) (S : Set (X×Y)) (hS : MeasurableSet S) :
    HasInvariantRandomChoice E (embeddedField e S) ↔ HasInvariantRandomChoice E S := by
  obtain ⟨r,hr,hR⟩ := he.exists_measurable_extend (g:=id) measurable_id (fun _=>inferInstance)
  have hi : LeftInverse r e := fun y=>congrFun hR y
  constructor
  · rintro ⟨Q,hM,hI,hOn⟩
    let : IsMarkovKernel Q := hM
    let K := Kernel.map Q r
    have hp : IsMarkovKernel K := Kernel.IsMarkovKernel.map Q hr
    let : IsMarkovKernel K := hp
    refine ⟨K,hp,?_ ,?_⟩
    · intro x y h
      rw [show K x=_ from Kernel.map_apply Q hr x,show K y=_ from Kernel.map_apply Q hr y,hI x y h]
    · intro x
      apply le_antisymm (by simpa only [measure_univ] using measure_mono (μ:=K x) (subset_univ (JointSection S x)))
      rw [show K x (JointSection S x)=Q x (r ⁻¹' JointSection S x) from
        Kernel.map_apply' Q hr x (measurable_jointSection hS x),← hOn x]
      apply measure_mono
      rw [embeddedField_section]
      rintro _ ⟨y,hy,rfl⟩
      rwa [mem_preimage,hi]
  · rintro ⟨K,hM,hI,hOn⟩
    let : IsMarkovKernel K := hM
    let Q := Kernel.map K e
    have hp : IsMarkovKernel Q := Kernel.IsMarkovKernel.map K he.measurable
    refine ⟨Q,hp,?_ ,?_⟩
    · intro x y h
      rw [show Q x=_ from Kernel.map_apply K he.measurable x,
        show Q y=_ from Kernel.map_apply K he.measurable y,hI x y h]
    · intro x
      have hs := measurable_jointSection (embeddedField_borel e he S hS) x
      rw [show Q x (JointSection (embeddedField e S) x)=_ from Kernel.map_apply' K he.measurable x hs,
        embeddedField_section,he.injective.preimage_image,hOn x]

#print axioms strictChoice_embed_iff
#print axioms randomized_embed_iff
end
end InvariantsUniversality.CompactRandomChoice

namespace InvariantsUniversality.CompactRandomChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.HKLColoring (graphOf)
open scoped Classical ENNReal
noncomputable section
variable {X : Type u} {Y : Type v} {Z : Type w}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

theorem atomic_embed_iff [Nonempty Y] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]
    (e : Y→Z) (he : MeasurableEmbedding e) (E : Setoid X) (S : Set (X×Y)) :
    HasInvariantAtomKernel E (embeddedField e S) ↔ HasInvariantAtomKernel E S := by
  obtain ⟨r,hr,hR⟩ := he.exists_measurable_extend (g:=id) measurable_id (fun _=>inferInstance)
  have hi : LeftInverse r e := fun y=>congrFun hR y
  constructor
  · rintro ⟨Q,hM,hI,hA⟩
    let : IsMarkovKernel Q := hM
    refine ⟨Kernel.map Q r,Kernel.IsMarkovKernel.map Q hr,?_ ,?_⟩
    · intro x y h
      rw [Kernel.map_apply _ hr,Kernel.map_apply _ hr,hI x y h]
    · intro x
      obtain ⟨z,hz,hzμ⟩ := hA x
      change z∈JointSection (embeddedField e S) x at hz
      rw [embeddedField_section] at hz
      obtain ⟨a,ha,rfl⟩ := hz
      refine ⟨a,ha,hzμ.trans_le ?_⟩
      rw [Kernel.map_apply' Q hr x (measurableSet_singleton a)]
      apply measure_mono
      exact singleton_subset_iff.mpr (hi a)
  · rintro ⟨K,hM,hI,hA⟩
    let : IsMarkovKernel K := hM
    refine ⟨Kernel.map K e,Kernel.IsMarkovKernel.map K he.measurable,?_ ,?_⟩
    · intro x y h
      rw [Kernel.map_apply _ he.measurable,Kernel.map_apply _ he.measurable,hI x y h]
    · intro x
      obtain ⟨a,ha,hμ⟩ := hA x
      refine ⟨e a,⟨(x,a),ha,rfl⟩,?_⟩
      have heq : e ⁻¹' {e a}={a} := by ext b; exact he.injective.eq_iff
      rwa [Kernel.map_apply' K he.measurable x (measurableSet_singleton (e a)),heq]

variable [TopologicalSpace Y] [TopologicalSpace Z]

omit [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] in
theorem kelleyAtLeast_map_iff {J : Type*} (e : Y→Z) (he : Continuous e) (hI : Injective e)
    (F : J→Compacts Y) (a : ℝ) (ha : 0<a) :
    KelleyAtLeast (fun j=>Compacts.map e he (F j)) a ↔ KelleyAtLeast F a := by
  have hs (j : J) (y : Y) :
      (Compacts.map e he (F j) : Set Z).indicator (fun _=>(1:ℝ)) (e y)=
      (F j : Set Y).indicator (fun _=>(1:ℝ)) y := by
    have hm : e y∈(Compacts.map e he (F j) : Set Z) ↔ y∈(F j : Set Y) := by
      change e y∈e '' (F j : Set Y) ↔ _
      exact hI.mem_set_image
    simp only [Set.indicator_apply,hm]
  constructor
  · intro h n hn s
    obtain ⟨z,hz⟩ := h n hn s
    have hR : z∈range e := by
      by_contra hnR
      have h0 (j : J) : (Compacts.map e he (F j) : Set Z).indicator (fun _=>(1:ℝ)) z=0 :=
        indicator_of_notMem (fun hz=>hnR (image_subset_range _ _ hz)) _
      simp only [h0,Finset.sum_const_zero,zero_div] at hz
      exact (not_le_of_gt ha) hz
    obtain ⟨y,rfl⟩ := hR
    exact ⟨y,by simpa only [hs] using hz⟩
  · intro h n hn s
    obtain ⟨y,hy⟩ := h n hn s
    exact ⟨e y,by simpa only [hs] using hy⟩

omit [MeasurableSpace Y] [MeasurableSpace Z] in
theorem kelleyCover_map_iff (e : Y→Z) (he : Continuous e) (hI : Injective e)
    (E : Setoid X) (K : ℕ→X→Compacts Y) (a : ℝ) (ha : 0<a) :
    KelleyCover E (fun n x=>Compacts.map e he (K n x)) a ↔ KelleyCover E K a := by
  constructor
  · rintro ⟨j,B,hB,hCov,h⟩
    exact ⟨j,B,hB,hCov,fun k x=>(kelleyAtLeast_map_iff e he hI _ a ha).1 (h k x)⟩
  · rintro ⟨j,B,hB,hCov,h⟩
    exact ⟨j,B,hB,hCov,fun k x=>(kelleyAtLeast_map_iff e he hI _ a ha).2 (h k x)⟩

theorem printed_intersection_choice_ordinary [StandardBorelSpace X] [PolishSpace Y] [BorelSpace Y]
    (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (S : Set (X×Y)) (hS : MeasurableSet S) (hN : ∀ x,(JointSection S x).Nonempty)
    (hInv : ∀ x y,E x y→JointSection S x=JointSection S y)
    (K : ℕ→X→Compacts Y) (hK : ∀ n,@Measurable X (Compacts Y) _ (borel _) (K n))
    (hMono : ∀ x,Monotone (fun n=>(K n x : Set Y)))
    (hEx : ∀ x,JointSection S x=⋃ j,(K j x : Set Y)) :
    (KelleyCover E K 1 ↔ HasInvariantStrictChoice E S) ∧
    (KelleyCover E K 1 ↔ HasInvariantAtomKernel E S) ∧
    ∀ a : ℝ, 0<a→a<1→(KelleyCover E K a ↔ HasInvariantRandomChoice E S) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · let f : X→Y := hX.elim
    have hf : Measurable f := fun U _=>by
      have he : f ⁻¹' U=∅ := by ext x; exact hX.elim x
      rw [he]
      exact MeasurableSet.empty
    have hC (a : ℝ) : KelleyCover E K a :=
      ⟨id,fun _=>∅,fun _=>MeasurableSet.empty,fun x=>hX.elim x,fun _ x=>hX.elim x⟩
    have hs : HasInvariantStrictChoice E S := ⟨f,hf,fun x=>hX.elim x,fun x=>hX.elim x⟩
    have hA : HasInvariantAtomKernel E S :=
      ⟨Kernel.deterministic f hf,inferInstance,fun x=>hX.elim x,fun x=>hX.elim x⟩
    have hP : HasInvariantRandomChoice E S :=
      ⟨Kernel.deterministic f hf,inferInstance,fun x=>hX.elim x,fun x=>hX.elim x⟩
    exact ⟨⟨fun _=>hs,fun _=>hC 1⟩,⟨fun _=>hA,fun _=>hC 1⟩,
      fun a _ _=>⟨fun _=>hP,fun _=>hC a⟩⟩
  · let : Nonempty Y := ⟨(hN (Classical.choice hX)).choose⟩
    let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric _
    let Z := ℕ→Set.Icc (0:ℝ) 1
    let : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric _
    let : Nonempty Z := ⟨fun _=>⟨0,by simp⟩⟩
    obtain ⟨f,hf⟩ : ∃ f : Y→Z,Topology.IsEmbedding f :=
      Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X:=Y)
    have hfB : MeasurableEmbedding f := hf.continuous.measurable.measurableEmbedding hf.injective
    let S' := embeddedField f S
    let K' (n : ℕ) (x : X) := Compacts.map f hf.continuous (K n x)
    have hS' : MeasurableSet S' := embeddedField_borel f hfB S hS
    have hE' (x : X) : JointSection S' x=⋃ j,(K' j x : Set Z) := by
      rw [show JointSection S' x=f '' JointSection S x from embeddedField_section f S x,hEx,
        Set.image_iUnion]
      rfl
    have hI' (x y : X) (h : E x y) : JointSection S' x=JointSection S' y := by
      simp only [S',embeddedField_section,hInv x y h]
    have hM' (x : X) : Monotone (fun n=>(K' n x : Set Z)) :=
      fun _ _ h => image_mono (hMono x h)
    have hK' (n : ℕ) : @Measurable X (Compacts Z) _ (borel _) (K' n) := by
      let : MeasurableSpace (Compacts Y) := borel _
      let : BorelSpace (Compacts Y) := ⟨rfl⟩
      let : MeasurableSpace (Compacts Z) := borel _
      let : BorelSpace (Compacts Z) := ⟨rfl⟩
      exact hf.continuous.compacts_map.measurable.comp (hK n)
    have hCover (a : ℝ) (ha : 0<a) : KelleyCover E K a ↔ KelleyCover E K' a :=
      (kelleyCover_map_iff f hf.continuous hf.injective E K a ha).symm
    have hFull := (hCover 1 zero_lt_one).trans (fullCover_iff_strict E hE S' hS' hI' K' hK' hE')
    exact ⟨hFull.trans (strictChoice_embed_iff f hfB E S),
      hFull.trans ((strict_iff_atomKernel E S' hS' hI').trans (atomic_embed_iff f hfB E S)),
      fun a ha ha1=>(hCover a ha).trans ((fractionalCover_iff_randomized E hE S' hS' hI' K' hK' hM' hE' a ha ha1).trans
        (randomized_embed_iff f hfB E S hS))⟩

#print axioms printed_intersection_choice_ordinary
end
end InvariantsUniversality.CompactRandomChoice

namespace InvariantsUniversality.CompactRandomChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

noncomputable section
variable {Z : Type u} {Y : Type v} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def lawPositive (C : CompactAnswerCodes (ProbabilityMeasure Y)) (H : Set (Z×Y)) :
    Set (Z×AnswerBaire) :=
  {s | s.2∈goodLawReads C {y | (s.1,y)∈H} (ENNReal.ofReal (1/2))}

def lawNegative (C : CompactAnswerCodes (ProbabilityMeasure Y)) (H : Set (Z×Y)) :
    Set (Z×AnswerBaire) :=
  (Prod.snd ⁻¹' (binaryCompact : Set AnswerBaire))ᶜ ∪
    {s | ENNReal.ofReal (1/2)≤(C.read s.2 : Measure Y) {y | (s.1,y)∈H}}

omit [MetricSpace Y] [BorelSpace Y] in
theorem half_mass_complement_iff (μ : ProbabilityMeasure Y) {S : Set Y} (hS : MeasurableSet S) :
    ENNReal.ofReal (1/2)≤(μ : Measure Y) Sᶜ ↔ (μ : Measure Y) S≤ENNReal.ofReal (1/2) := by
  rw [measure_compl hS (measure_ne_top _ _),measure_univ,
    ← ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top]
  have h1 : (μ : Measure Y) S ≤ 1 := by simpa only [measure_univ] using (measure_mono (μ:=(μ : Measure Y)) (subset_univ S))
  rw [ENNReal.toReal_sub_of_le h1 ENNReal.one_ne_top,ENNReal.toReal_one,
    ENNReal.toReal_ofReal (by norm_num)]
  exact ⟨fun h=>by linarith,fun h=>by linarith⟩

theorem lawSigns_exact (C : CompactAnswerCodes (ProbabilityMeasure Y))
    (H N : Set (Z×Y)) (z : Z) (b : AnswerBaire)
    (hB : MeasurableSet {y | (z,y)∈H}) (hN : ∀ y,(z,y)∈N ↔ (z,y)∉H) :
    (z,b)∈lawNegative C N ↔ (z,b)∉lawPositive C H := by
  have hE : {y | (z,y)∈N}=({y | (z,y)∈H}:Set Y)ᶜ := Set.ext hN
  change (b∉(binaryCompact : Set AnswerBaire) ∨ ENNReal.ofReal (1/2)≤
    (C.read b : Measure Y) {y | (z,y)∈N}) ↔
    ¬ (b∈(binaryCompact : Set AnswerBaire) ∧ ENNReal.ofReal (1/2)<
      (C.read b : Measure Y) {y | (z,y)∈H})
  rw [hE,half_mass_complement_iff (C.read b) hB,not_and_or,not_lt]

variable [CompactSpace Y] [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

theorem lawPositive_analytic (C : CompactAnswerCodes (ProbabilityMeasure Y))
    (H : Set (Z×Y)) (hH : AnalyticSet H) : AnalyticSet (lawPositive C H) := by
  have hC := ((binaryCompact.isCompact.isClosed.preimage (continuous_snd :
    Continuous (Prod.snd : Z×AnswerBaire→AnswerBaire)))).analyticSet
  exact InvariantsUniversality.HKLColoring.analytic_inter hC
    (analytic_section_mass_gt H hH C.read C.hRead (ENNReal.ofReal (1/2)))

theorem lawNegative_analytic (C : CompactAnswerCodes (ProbabilityMeasure Y))
    (H : Set (Z×Y)) (hH : AnalyticSet H) : AnalyticSet (lawNegative C H) := by
  have hC := ((binaryCompact.isCompact.isClosed.preimage (continuous_snd :
    Continuous (Prod.snd : Z×AnswerBaire→AnswerBaire))).isOpen_compl.measurableSet).analyticSet
  let B : Bool→Set (Z×AnswerBaire) := fun b=>if b then (Prod.snd ⁻¹' (binaryCompact : Set AnswerBaire))ᶜ
    else {s | ENNReal.ofReal (1/2)≤(C.read s.2 : Measure Y) {y | (s.1,y)∈H}}
  have hB (b : Bool) : AnalyticSet (B b) := by
    cases b
    · exact analytic_section_mass_ge_pos H hH C.read C.hRead (1/2) (by norm_num)
    · exact hC
  convert AnalyticSet.iUnion hB using 1
  ext s
  simp [lawNegative, B, Bool.exists_bool, or_comm]

#print axioms lawSigns_exact
#print axioms lawPositive_analytic
#print axioms lawNegative_analytic
end
end InvariantsUniversality.CompactRandomChoice


namespace InvariantsUniversality.CompactRandomChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.AnchorLookup (e0_flip e0_generically_constant_on_residual)
open InvariantsUniversality.CubeTrace (E0 e0_iff_eventual)
open InvariantsUniversality.Transport.SimultaneousImprovement (JointSection)
open scoped Classical ENNReal Topology

noncomputable section

theorem e0_flip_complete (x y : Tape) (h : E0 x y) : ∃ S : Finset ℕ,JPCube.flip S x=y := by
  obtain ⟨n,hn⟩ := (e0_iff_eventual x y).mp h
  let S := (Finset.range n).filter (fun i=>x i≠y i)
  refine ⟨S,funext fun i=>?_⟩
  by_cases hi : x i=y i
  · have hs : i∉S := by simp [S,hi]
    simp [JPCube.flip,hs,hi]
  · have hi' : i<n := lt_of_not_ge (fun hL=>hi (hn i hL))
    have hs : i∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi',hi⟩
    simp only [JPCube.flip,hs,ite_true]
    cases hxi : x i <;> cases hyi : y i <;> simp_all

theorem e0_equiv_actual : Equivalence E0 := by
  refine ⟨fun x=>(e0_iff_eventual x x).2 ⟨0,fun _ _=>rfl⟩,?_ ,?_⟩
  · intro x y h
    obtain ⟨n,hn⟩ := (e0_iff_eventual x y).1 h
    exact (e0_iff_eventual y x).2 ⟨n,fun k hk=>(hn k hk).symm⟩
  · intro x y z h1 h2
    obtain ⟨m,hm⟩ := (e0_iff_eventual x y).1 h1
    obtain ⟨n,hn⟩ := (e0_iff_eventual y z).1 h2
    exact (e0_iff_eventual x z).2 ⟨max m n,fun k hk=>(hm k ((le_max_left _ _).trans hk)).trans
      (hn k ((le_max_right _ _).trans hk))⟩

def e0Saturate (S : Set Tape) : Set Tape := {x | ∃ y,E0 x y ∧ y∈S}

theorem e0Saturate_eq_flip_union (S : Set Tape) :
    e0Saturate S=⋃ T : Finset ℕ,JPCube.flip T ⁻¹' S := by
  ext x
  constructor
  · rintro ⟨y,he,hy⟩
    obtain ⟨T,rfl⟩ := e0_flip_complete x y he
    exact mem_iUnion.mpr ⟨T,hy⟩
  · intro hx
    obtain ⟨T,hT⟩ := mem_iUnion.mp hx
    exact ⟨JPCube.flip T x,e0_flip _ _,hT⟩

theorem xor_preserves_e0_left {x y : Tape} (h : E0 x y) (z : Tape) :
    E0 (rawXor x z) (rawXor y z) := by
  obtain ⟨n,hn⟩ := (e0_iff_eventual x y).1 h
  exact (e0_iff_eventual _ _).2 ⟨n,fun k hk=>by simp only [rawXor,hn k hk]⟩

/-- One actual Fσ, Haar-conull, E₀-invariant middle witness with
meager horizontal sections, constructed from the already checked
small-dense-open budgets. -/
theorem exists_middle_seed :
    ∃ P : Set (Tape×Tape), ∃ K : (Finset ℕ×ℕ)→Set (Tape×Tape),
      P=⋃ i,K i ∧ (∀ i,IsClosed (K i)) ∧
      (∀ x y,E0 x y→JointSection P x=JointSection P y) ∧
      (∀ x,fairHaar (JointSection P x)=1) ∧
      ∀ y,IsMeagre {x | (x,y)∈P} := by
  choose U ho hd hb using fun n=>dense_open_budget (budget n) (budget_pos n)
  let G (n : ℕ) : Set Tape := ⋂ m ≥ n,(U m)ᶜ
  let M0 : Set Tape := ⋃ n,G n
  let M := e0Saturate M0
  let P : Set (Tape×Tape) := {p | rawXor p.1 p.2∈M}
  let K (i : Finset ℕ×ℕ) : Set (Tape×Tape) :=
    (fun p=>JPCube.flip i.1 (rawXor p.1 p.2)) ⁻¹' G i.2
  have hGC (n : ℕ) : IsClosed (G n) := isClosed_iInter (fun m=>isClosed_iInter fun _=>(ho m).isClosed_compl)
  have hEq : P=⋃ i,K i := by
    ext ⟨x,y⟩
    change rawXor x y∈M ↔ _
    rw [show M=e0Saturate M0 from rfl,e0Saturate_eq_flip_union]
    constructor
    · intro h
      obtain ⟨T,hT⟩ := mem_iUnion.mp h
      obtain ⟨n,hn⟩ := mem_iUnion.mp (show JPCube.flip T (rawXor x y)∈M0 from hT)
      exact mem_iUnion.mpr ⟨(T,n),hn⟩
    · intro h
      obtain ⟨⟨T,n⟩,hn⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨T,mem_iUnion.mpr ⟨n,hn⟩⟩
  have hMC : MeasurableSet M := by
    rw [show M=e0Saturate M0 from rfl,e0Saturate_eq_flip_union]
    exact MeasurableSet.iUnion (fun T=>(JPCube.continuous_flip T).measurable
      (MeasurableSet.iUnion fun n=>(hGC n).measurableSet))
  have ht : (∑' n,fairHaar (U n))≠∞ :=
    ne_top_of_le_ne_top budget_tsum_finite (ENNReal.tsum_le_tsum hb)
  have ae0 : ∀ᵐ z ∂fairHaar,z∈M0 := by
    filter_upwards [ae_eventually_notMem ht] with z hz
    obtain ⟨n,hn⟩ := eventually_atTop.mp hz
    exact mem_iUnion.mpr ⟨n,mem_iInter.mpr fun m=>mem_iInter.mpr fun hm=>hn m hm⟩
  have measureM : fairHaar M=1 := by
    rw [← measure_univ (μ:=fairHaar)]
    apply measure_congr
    filter_upwards [ae0] with z hz
    exact propext ⟨fun _=>mem_univ _,fun _=>⟨z,e0_equiv_actual.refl z,hz⟩⟩
  refine ⟨P,K,hEq,fun i=>(hGC i.2).preimage ((JPCube.continuous_flip i.1).comp rawXor_cont),?_ ,?_ ,?_⟩
  · intro x y hxy
    ext z
    have he := xor_preserves_e0_left hxy z
    change (∃ w,E0 (rawXor x z) w ∧ w∈M0) ↔ (∃ w,E0 (rawXor y z) w ∧ w∈M0)
    exact ⟨fun ⟨w,hw,hm⟩=>⟨w,e0_equiv_actual.trans (e0_equiv_actual.symm he) hw,hm⟩,
      fun ⟨w,hw,hm⟩=>⟨w,e0_equiv_actual.trans he hw,hm⟩⟩
  · intro x
    change fairHaar (rawXor x ⁻¹' M)=1
    rw [fairHaar_preimage_xor _ hMC,measureM]
  · intro y
    obtain ⟨e,he⟩ := rawXor_homeomorph y
    have hH : {x | (x,y)∈P}=⋃ i : Finset ℕ×ℕ,{x | JPCube.flip i.1 (rawXor y x)∈G i.2} := by
      ext x
      change (x,y)∈P ↔ _
      rw [show (x,y)∈P ↔ _ from Set.ext_iff.mp hEq (x,y)]
      simp only [K,mem_iUnion,mem_preimage,mem_ofPred_eq,rawXor_comm x y]
    rw [hH]
    apply isMeagre_iUnion
    intro ⟨T,n⟩
    have hOpen : IsOpen ((rawXor y) ⁻¹' JPCube.flip T ⁻¹' U n) :=
      (ho n).preimage ((JPCube.continuous_flip T).comp (rawXor_translate_cont y))
    have hDense : Dense ((rawXor y) ⁻¹' JPCube.flip T ⁻¹' U n) := by
      rw [← he]
      exact (JPCube.dense_flip_preimage T (hd n)).preimage e.isOpenMap
    apply ((isClosed_compl_and_isNowhereDense_compl.mpr ⟨hOpen,hDense⟩).2.isMeagre).mono
    intro x hx
    exact mem_iInter.mp (mem_iInter.mp hx n) le_rfl


def middleE0Setoid : Setoid Tape := ⟨E0,e0_equiv_actual⟩

theorem middle_seed_randomized_not_strict :
    ∃ P : Set (Tape×Tape), MeasurableSet P ∧
      (∀ x y,middleE0Setoid x y→JointSection P x=JointSection P y) ∧
      (∀ x,(JointSection P x).Nonempty ∧ IsSigmaCompact (JointSection P x)) ∧
      HasInvariantRandomChoice middleE0Setoid P ∧ ¬HasInvariantStrictChoice middleE0Setoid P := by
  obtain ⟨P,K,hP,hK,hI,hMeasure,hMeager⟩ := exists_middle_seed
  have mP : MeasurableSet P := by rw [hP]; exact MeasurableSet.iUnion fun i=>(hK i).measurableSet
  refine ⟨P,mP,hI,?_ ,?_ ,?_⟩
  · intro x
    have hN : (JointSection P x).Nonempty := by
      by_contra hh0
      have e := Set.not_nonempty_iff_eq_empty.mp hh0
      have hh := hMeasure x
      rw [e,measure_empty] at hh
      exact zero_ne_one hh
    refine ⟨hN,?_⟩
    have he : JointSection P x=⋃ i,{y | (x,y)∈K i} := by
      unfold JointSection
      ext y
      simp only [mem_ofPred_eq,hP,mem_iUnion]
    rw [he]
    exact isSigmaCompact_iUnion_of_isCompact _ (fun i=>((hK i).preimage
      (continuous_const.prodMk continuous_id)).isCompact)
  · let Q := Kernel.const Tape fairHaar
    exact ⟨Q,inferInstance,fun x y _=>rfl,hMeasure⟩
  · rintro ⟨g,hg,hG,hS⟩
    obtain ⟨y,hy⟩ := e0_generically_constant_on_residual (C:=(univ : Set Tape))
      MeasurableSet.univ Filter.univ_mem (f:=fun x=>g x.val) (hg.comp measurable_subtype_coe)
      (fun x z h=>hG x.val z.val h)
    apply not_isMeagre_of_mem_residual hy
    apply (hMeager y).mono
    rintro x ⟨_,hx⟩
    exact hx ▸ hS x

#print axioms middle_seed_randomized_not_strict

#print axioms exists_middle_seed
end
end InvariantsUniversality.CompactRandomChoice

namespace InvariantsUniversality.CompactRandomChoice
open Set Function Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open InvariantsUniversality.CubeTrace (E0)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.AnchorLookup (e0_generically_constant_on_residual e0_class_meagre)
open InvariantsUniversality.Transport.SimultaneousImprovement (JointSection)
open scoped Classical ENNReal Topology
noncomputable section

abbrev TreeGateSource := AnswerBaire×Tape

def treeSourcedE0 : Setoid TreeGateSource where
  r x y := x.1=y.1 ∧ E0 x.2 y.2
  iseqv := ⟨fun x=>⟨rfl,e0_equiv_actual.refl x.2⟩,
    fun e=>⟨e.1.symm,e0_equiv_actual.symm e.2⟩,
    fun e f=>⟨e.1.trans f.1,e0_equiv_actual.trans e.2 f.2⟩⟩

def e0ClassField : Set (Tape×Tape) := {p | E0 p.1 p.2}

theorem e0ClassField_no_strict : ¬HasInvariantStrictChoice middleE0Setoid e0ClassField := by
  rintro ⟨g,hg,hG,hS⟩
  obtain ⟨y,hy⟩ := e0_generically_constant_on_residual (C:=(univ : Set Tape))
    MeasurableSet.univ Filter.univ_mem (f:=fun x=>g x.val) (hg.comp measurable_subtype_coe)
    (fun x z h=>hG x.val z.val h)
  exact not_isMeagre_of_mem_residual hy ((e0_class_meagre y).mono (by
    rintro x ⟨_,hx⟩
    exact e0_equiv_actual.symm (hx ▸ hS x)))

theorem e0ClassField_countable (x : Tape) : (JointSection e0ClassField x).Countable := by
  exact (countable_range (fun F : Finset ℕ=>JPCube.flip F x)).mono (by
    intro y hy
    exact e0_flip_complete x y hy)

theorem e0ClassField_no_random : ¬HasInvariantRandomChoice middleE0Setoid e0ClassField := by
  intro h
  have hAtom := randomized_countable_yields_atoms middleE0Setoid e0ClassField e0ClassField_countable h
  have hBor : MeasurableSet e0ClassField := by
    have e : e0ClassField=⋃ n : ℕ, ⋂ k ≥ n,{p : Tape×Tape | p.1 k=p.2 k} := by
      ext p
      simpa only [e0ClassField,mem_ofPred_eq,mem_iUnion,mem_iInter]
        using InvariantsUniversality.CubeTrace.e0_iff_eventual p.1 p.2
    rw [e]
    exact MeasurableSet.iUnion fun n=>MeasurableSet.iInter fun k=>MeasurableSet.iInter fun _=>
      measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst)
        ((measurable_pi_apply k).comp measurable_snd)
  let : MetricSpace Tape := TopologicalSpace.metrizableSpaceMetric _
  have hI (x y : Tape) (e : middleE0Setoid x y) :
      JointSection e0ClassField x=JointSection e0ClassField y :=
    Set.ext fun z=>⟨fun h=>e0_equiv_actual.trans (e0_equiv_actual.symm e) h,
      fun h=>e0_equiv_actual.trans e h⟩
  exact e0ClassField_no_strict ((strict_iff_atomKernel _ _ hBor hI).2 hAtom)

def treeTwoGateField (T S : Set AnswerBaire) (M : Set (Tape×Tape)) : Set (TreeGateSource×Tape) :=
  {p | if p.1.1∈T then (p.1.2,p.2)∈e0ClassField
       else if p.1.1∈S then (p.1.2,p.2)∈M else p.2=(fun _=>false)}

theorem treeTwoGate_random_iff (T S : Set AnswerBaire) (hS : MeasurableSet S)
    (M : Set (Tape×Tape)) (hM : HasInvariantRandomChoice middleE0Setoid M) :
    HasInvariantRandomChoice treeSourcedE0 (treeTwoGateField T S M) ↔ T=∅ := by
  constructor
  · rintro ⟨K,hKin,hKe,hKs⟩
    by_contra hn
    obtain ⟨a,ha⟩ := Set.nonempty_iff_ne_empty.mpr hn
    let i : Tape→TreeGateSource := fun s=>(a,s)
    have hi : Measurable i := measurable_const.prodMk measurable_id
    let : IsMarkovKernel K := hKin
    let Q := Kernel.comap K i hi
    apply e0ClassField_no_random
    refine ⟨Q,inferInstance,fun x y he=>hKe (i x) (i y) ⟨rfl,he⟩,?_⟩
    intro x
    have hh : JointSection (treeTwoGateField T S M) (i x)=JointSection e0ClassField x := by
      ext y
      change (if a∈T then (x,y)∈e0ClassField else _) ↔ (x,y)∈e0ClassField
      rw [ite_eq_left ha]
    exact hh ▸ hKs (i x)
  · intro ht
    obtain ⟨K,hK,hI,hOk⟩ := hM
    let : IsMarkovKernel K := hK
    let Q := Kernel.comap K Prod.snd (measurable_snd : Measurable (Prod.snd : TreeGateSource→Tape))
    let ν := Kernel.deterministic (fun _ : TreeGateSource=>(fun _ : ℕ=>false))
      (measurable_const : Measurable (fun _ : TreeGateSource=>(fun _ : ℕ=>false)))
    let A : Set TreeGateSource := Prod.fst ⁻¹' S
    let L := Kernel.piecewise (measurable_fst hS) Q ν
    refine ⟨L,inferInstance,?_ ,?_⟩
    · intro x y e
      have he : x.1=y.1 := e.1
      change (Kernel.piecewise _ Q ν) x=(Kernel.piecewise _ Q ν) y
      rw [Kernel.piecewise_apply,Kernel.piecewise_apply]
      by_cases h : x∈A
      · have h' : y∈A := by simpa only [A,mem_preimage,he] using h
        rw [ite_eq_left (show x∈Prod.fst ⁻¹' S from h),ite_eq_left (show y∈Prod.fst ⁻¹' S from h')]
        exact hI x.2 y.2 e.2
      · have h' : y∉A := by simpa only [A,mem_preimage,he] using h
        rw [ite_eq_right h,ite_eq_right h']
        rfl
    · intro x
      change (Kernel.piecewise _ Q ν) x (JointSection (treeTwoGateField T S M) x)=1
      rw [Kernel.piecewise_apply]
      by_cases h : x∈A
      · have hh : JointSection (treeTwoGateField T S M) x=JointSection M x.2 := by
          ext y
          change (if x.1∈T then _ else if x.1∈S then (x.2,y)∈M else _) ↔ _
          simp only [ht,mem_empty_iff_false,ite_false,ite_eq_left (show x.1∈S from h)]
          rfl
        rw [ite_eq_left h,hh]
        exact hOk x.2
      · have hh : JointSection (treeTwoGateField T S M) x={fun _ : ℕ=>false} := by
          ext y
          change (if x.1∈T then _ else if x.1∈S then _ else y=(fun _ : ℕ=>false)) ↔ _
          simp only [ht,mem_empty_iff_false,ite_false,ite_eq_right (show x.1∉S from h),mem_singleton_iff]
        rw [ite_eq_right h,hh]
        exact Measure.dirac_apply_of_mem (mem_singleton _)

theorem treeTwoGate_strict_iff (T S : Set AnswerBaire) (M : Set (Tape×Tape))
    (hM : ¬HasInvariantStrictChoice middleE0Setoid M) :
    HasInvariantStrictChoice treeSourcedE0 (treeTwoGateField T S M) ↔ T=∅ ∧ S=∅ := by
  constructor
  · rintro ⟨g,hg,hI,hC⟩
    have ht : T=∅ := by
      by_contra h
      obtain ⟨a,ha⟩ := Set.nonempty_iff_ne_empty.mpr h
      apply e0ClassField_no_strict
      refine ⟨fun s=>g (a,s),hg.comp (measurable_const.prodMk measurable_id),?_ ,?_⟩
      · exact fun x y e=>hI (a,x) (a,y) ⟨rfl,e⟩
      · intro x
        have hh := hC (a,x)
        change (if a∈T then (x,g (a,x))∈e0ClassField else _) at hh
        rwa [ite_eq_left ha] at hh
    refine ⟨ht,?_⟩
    by_contra h
    obtain ⟨a,ha⟩ := Set.nonempty_iff_ne_empty.mpr h
    apply hM
    refine ⟨fun s=>g (a,s),hg.comp (measurable_const.prodMk measurable_id),?_ ,?_⟩
    · exact fun x y e=>hI (a,x) (a,y) ⟨rfl,e⟩
    · intro x
      have hh := hC (a,x)
      change (if a∈T then _ else if a∈S then (x,g (a,x))∈M else _) at hh
      simpa only [ht,mem_empty_iff_false,ite_false,ite_eq_left ha] using hh
  · rintro ⟨hT,hS⟩
    refine ⟨fun _ _=>false,measurable_const,fun _ _ _=>rfl,?_⟩
    intro x
    change (if x.1∈T then _ else if x.1∈S then _ else (fun _ : ℕ=>false)=(fun _=>false))
    simp only [hT,hS,mem_empty_iff_false,ite_false]


theorem treeTwoGate_inv (T S : Set AnswerBaire) (M : Set (Tape×Tape))
    (hMI : ∀ x y,middleE0Setoid x y→JointSection M x=JointSection M y) :
    ∀ x y,treeSourcedE0 x y→JointSection (treeTwoGateField T S M) x=
      JointSection (treeTwoGateField T S M) y := by
  intro x y e
  refine Set.ext fun z=>?_ 
  change (if x.1∈T then E0 x.2 z else if x.1∈S then z∈JointSection M x.2 else _) ↔
    (if y.1∈T then E0 y.2 z else if y.1∈S then z∈JointSection M y.2 else _)
  rw [e.1,hMI x.2 y.2 e.2]
  by_cases h : y.1∈T
  · simp only [h,ite_true]
    exact ⟨fun θ=>e0_equiv_actual.trans (e0_equiv_actual.symm e.2) θ,
      fun θ=>e0_equiv_actual.trans e.2 θ⟩
  · simp only [h,ite_false]

theorem treeTwoGate_good (T S : Set AnswerBaire) (M : Set (Tape×Tape))
    (hM : ∀ x,(JointSection M x).Nonempty ∧ IsSigmaCompact (JointSection M x)) :
    ∀ x, (JointSection (treeTwoGateField T S M) x).Nonempty ∧
      IsSigmaCompact (JointSection (treeTwoGateField T S M) x) := by
  intro x
  by_cases hT : x.1∈T
  · have he : JointSection (treeTwoGateField T S M) x=JointSection e0ClassField x.2 := by
      ext y
      change (if x.1∈T then _ else _) ↔ (x.2,y)∈e0ClassField
      rw [ite_eq_left hT]
    rw [he]
    refine ⟨⟨x.2,e0_equiv_actual.refl _⟩,?_⟩
    let Q := JointSection e0ClassField x.2
    let : Countable Q := e0ClassField_countable x.2
    have hCover : (⋃ y : Q,{y.val})=Q := by ext y; simp
    change IsSigmaCompact Q
    rw [← hCover]
    exact isSigmaCompact_iUnion_of_isCompact _ (fun y=>isCompact_singleton)
  · by_cases hS : x.1∈S
    · have he : JointSection (treeTwoGateField T S M) x=JointSection M x.2 := by
        ext y
        change (if x.1∈T then _ else if x.1∈S then (x.2,y)∈M else _) ↔ (x.2,y)∈M
        rw [ite_eq_right hT,ite_eq_left hS]
      rw [he]
      exact hM _
    · have he : JointSection (treeTwoGateField T S M) x={fun _ : ℕ=>false} := by
        ext y
        change (if x.1∈T then _ else if x.1∈S then _ else y=(fun _ : ℕ=>false)) ↔ _
        rw [ite_eq_right hT,ite_eq_right hS,mem_singleton_iff]
      rw [he]
      exact ⟨singleton_nonempty _,isCompact_singleton.isSigmaCompact⟩


theorem e0ClassField_borel : MeasurableSet e0ClassField := by
  have e : e0ClassField=⋃ n : ℕ, ⋂ k ≥ n,{p : Tape×Tape | p.1 k=p.2 k} := by
    ext p
    simpa only [e0ClassField,mem_ofPred_eq,mem_iUnion,mem_iInter]
      using InvariantsUniversality.CubeTrace.e0_iff_eventual p.1 p.2
  rw [e]
  exact MeasurableSet.iUnion fun n=>MeasurableSet.iInter fun k=>MeasurableSet.iInter fun _=>
    measurableSet_eq_fun ((measurable_pi_apply k).comp measurable_fst)
      ((measurable_pi_apply k).comp measurable_snd)

theorem treeTwoGate_borel (T S : Set AnswerBaire) (hT : MeasurableSet T) (hS : MeasurableSet S)
    (M : Set (Tape×Tape)) (hM : MeasurableSet M) : MeasurableSet (treeTwoGateField T S M) := by
  let P : Set (TreeGateSource×Tape) := (fun p=>p.1.1) ⁻¹' T
  let Q : Set (TreeGateSource×Tape) := (fun p=>p.1.1) ⁻¹' S
  let L : Set (TreeGateSource×Tape) := (fun p=>(p.1.2,p.2)) ⁻¹' e0ClassField
  let N : Set (TreeGateSource×Tape) := (fun p=>(p.1.2,p.2)) ⁻¹' M
  let Z : Set (TreeGateSource×Tape) := Prod.snd ⁻¹' {fun _=>false}
  have e : treeTwoGateField T S M=(P∩L) ∪ (Pᶜ∩((Q∩N) ∪ (Qᶜ∩Z))) := by
    ext p
    by_cases h₁ : p.1.1∈T <;> by_cases h₂ : p.1.1∈S <;> simp [treeTwoGateField,P,Q,L,N,Z,h₁,h₂]
  have p : MeasurableSet P := hT.preimage measurable_fst.fst
  have q : MeasurableSet Q := hS.preimage measurable_fst.fst
  have l : MeasurableSet L := e0ClassField_borel.preimage (measurable_fst.snd.prodMk measurable_snd)
  have n : MeasurableSet N := hM.preimage (measurable_fst.snd.prodMk measurable_snd)
  have z : MeasurableSet Z := (measurableSet_singleton _).preimage measurable_snd
  rw [e]
  exact (p.inter l).union (p.compl.inter ((q.inter n).union (q.compl.inter z)))

#print axioms treeTwoGate_borel
#print axioms treeTwoGate_inv
#print axioms treeTwoGate_good

#print axioms treeTwoGate_random_iff
#print axioms treeTwoGate_strict_iff
end
end InvariantsUniversality.CompactRandomChoice
namespace InvariantsUniversality.CompactRandomChoice
open Set Function TopologicalSpace MeasureTheory ProbabilityTheory
open InvariantsUniversality.Transport.SimultaneousImprovement
open scoped Classical
noncomputable section
variable {X : Type u} {X' : Type v} {Y : Type w}
  [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]

def pulledField (f : X→X') (S : Set (X'×Y)) : Set (X×Y) := (Prod.map f id) ⁻¹' S

theorem strict_pullDomain_iff (e : X≃ᵐX') (E : Setoid X') (S : Set (X'×Y)) :
    HasInvariantStrictChoice (E.comap e) (pulledField e S) ↔ HasInvariantStrictChoice E S := by
  constructor
  · rintro ⟨g,hg,hI,hS⟩
    refine ⟨g ∘ e.symm,hg.comp e.symm.measurable,?_ ,?_⟩
    · intro x y h
      apply hI
      change E (e (e.symm x)) (e (e.symm y))
      simpa only [MeasurableEquiv.apply_symm_apply] using h
    · intro x
      have h := hS (e.symm x)
      change (e (e.symm x),g (e.symm x))∈S at h
      simpa only [MeasurableEquiv.apply_symm_apply,Function.comp_apply] using h
  · rintro ⟨g,hg,hI,hS⟩
    exact ⟨g ∘ e,hg.comp e.measurable,fun x y h=>hI (e x) (e y) h,fun x=>hS (e x)⟩

theorem randomized_pullDomain_iff (e : X≃ᵐX') (E : Setoid X') (S : Set (X'×Y)) :
    HasInvariantRandomChoice (E.comap e) (pulledField e S) ↔ HasInvariantRandomChoice E S := by
  constructor
  · rintro ⟨K,hM,hI,hS⟩
    let : IsMarkovKernel K := hM
    refine ⟨Kernel.comap K e.symm e.symm.measurable,inferInstance,?_ ,?_⟩
    · intro x y h
      rw [Kernel.comap_apply,Kernel.comap_apply]
      apply hI
      change E (e (e.symm x)) (e (e.symm y))
      simpa only [MeasurableEquiv.apply_symm_apply] using h
    · intro x
      rw [Kernel.comap_apply]
      have he : JointSection (pulledField e S) (e.symm x)=JointSection S x := by
        change JointSection S (e (e.symm x))=JointSection S x
        rw [MeasurableEquiv.apply_symm_apply]
      rw [← he]
      exact hS (e.symm x)
  · rintro ⟨K,hM,hI,hS⟩
    let : IsMarkovKernel K := hM
    exact ⟨Kernel.comap K e e.measurable,inferInstance,
      fun x y h=>hI (e x) (e y) h,fun x=>hS (e x)⟩

theorem strictChoice_yields_randomized (E : Setoid X) (S : Set (X×Y)) :
    HasInvariantStrictChoice E S → HasInvariantRandomChoice E S := by
  rintro ⟨g,hg,hI,hS⟩
  refine ⟨Kernel.deterministic g hg,inferInstance,?_ ,?_⟩
  · intro x y h
    change Measure.dirac (g x)=Measure.dirac (g y)
    rw [hI x y h]
  · intro x
    exact Measure.dirac_apply_of_mem (hS x)

#print axioms randomized_pullDomain_iff
#print axioms strictChoice_yields_randomized
end
end InvariantsUniversality.CompactRandomChoice

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function Topology TopologicalSpace MeasureTheory
open InvariantsUniversality.CompactRandomChoice
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open scoped Classical

abbrev GateAlphabet := Option Atom ⊕ BaireRectangle
abbrev gateTag := completeTag decodeWideTag
abbrev gateBase := completeBase wideFieldBasic

theorem gateTag_surjective : Surjective gateTag := by
  have hEven (n : ℕ) : gateTag (2*n)=(decodeWideTag n).map Sum.inl id := by
    unfold gateTag completeTag
    have h0 : (2*n)%2=0 := by omega
    have hD : (2*n)/2=n := by omega
    simp only [h0,ite_true,hD]
  rintro ((a|r)|b)
  · exact ⟨2*encodeWideTag (.inl a),by rw [hEven,decodeWideTag_encodeWideTag]; rfl⟩
  · exact completeTag_contains_rectangles decodeWideTag r
  · exact ⟨2*encodeWideTag (.inr b),by rw [hEven,decodeWideTag_encodeWideTag]; rfl⟩

noncomputable def fixedGateTagEncoder (a : GateAlphabet⊕Bool) : ℕ :=
  (gateTag_surjective a).choose

theorem fixedGateTagEncoder_exact (a : GateAlphabet⊕Bool) :
    gateTag (fixedGateTagEncoder a)=a := (gateTag_surjective a).choose_spec

noncomputable def packGate (c : Syntax GateAlphabet) : NatSyntax :=
  fun n=>fixedGateTagEncoder (c (wordAt n))

theorem packGate_interpret (c : Syntax GateAlphabet) : interpretTags gateTag (packGate c)=c := by
  funext t
  simp [interpretTags,packGate,wordAt,fixedGateTagEncoder_exact]

local instance : TopologicalSpace GateAlphabet := ⊥
local instance : DiscreteTopology GateAlphabet := ⟨rfl⟩

theorem packGate_continuous : Continuous packGate :=
  continuous_pi fun n=>(continuous_of_discreteTopology (f:=fixedGateTagEncoder)).comp (continuous_apply (wordAt n))

theorem hasGateCode (V : Set (Baire×Baire)) (hV : MeasurableSet V) :
    ∃ mid : Syntax GateAlphabet, ∃ h : rawValid mid,decodeRoot gateBase mid h=V := by
  have hEq : borel (Baire×Baire) = MeasurableSpace.generateFrom (range baireRectangle) :=
    baireRectangle_basis.borel_eq_generateFrom
  have hSub : range baireRectangle ⊆ range gateBase := by
    rintro _ ⟨r,rfl⟩
    exact ⟨.inr r,rfl⟩
  have hM : @MeasurableSet _ (MeasurableSpace.generateFrom (range gateBase)) V := by
    apply (MeasurableSpace.generateFrom_mono hSub) _
    rw [← hEq,← BorelSpace.measurable_eq]
    exact hV
  exact every_generated_set_has_rawCode gateBase (.inl (.some Atom.empty)) rfl V hM

def gateIf {A : Type*} (a b c : Syntax A) : Syntax A :=
  either (both a b) (both (negate a) c)

theorem gateIf_valid {A : Type*} {a b c : Syntax A} (ha : rawValid a) (hb : rawValid b) (hc : rawValid c) :
    rawValid (gateIf a b c) :=
  raw_valid_either (raw_valid_both ha hb) (raw_valid_both (raw_valid_negate ha) hc)

theorem gateIf_read {A Y : Type*} (base : A→Set Y)
    {a b c : Syntax A} (ha : rawValid a) (hb : rawValid b) (hc : rawValid c) (y : Y) :
    y∈decodeRoot base (gateIf a b c) (gateIf_valid ha hb hc) ↔
      if y∈decodeRoot base a ha then y∈decodeRoot base b hb else y∈decodeRoot base c hc := by
  unfold gateIf
  rw [decodeRoot_either base _ _ (raw_valid_both ha hb) (raw_valid_both (raw_valid_negate ha) hc),
    decodeRoot_both base a b ha hb,decodeRoot_both base (negate a) c (raw_valid_negate ha) hc,
    decodeRoot_negate base a ha]
  by_cases h : y∈decodeRoot base a ha <;> simp [h]

theorem continuous_gateIf {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {a b c : X→Syntax A} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x=>gateIf (a x) (b x) (c x)) :=
  continuous_either (continuous_both ha hb) (continuous_both (continuous_negate ha) hc)

def promoteAtom : Atom→GateAlphabet := fun a=>.inl (.some a)
def promoteGate (c : Syntax Atom) : Syntax GateAlphabet := mapRawAtoms promoteAtom c

theorem promoteGate_valid (a : Syntax Atom) (ha : rawValid a) : rawValid (promoteGate a) :=
  mapRawAtoms_acc promoteAtom _ ha

theorem promoteGate_bounded_read (c : Syntax Atom) (n : ℕ) (h : bounded n c) :
    decodeRoot gateBase (promoteGate c) (promoteGate_valid c ((bounded_is_actual_valid basic c n h).choose)) =
      (fun p : Baire×Baire => (decodeSource p.1,decodeBits p.2)) ⁻¹' eval basic n c := by
  have hValid := (bounded_is_actual_valid basic c n h).choose
  have hDec : decodeAt basic c [] hValid = eval basic n c := (bounded_is_actual_valid basic c n h).choose_spec
  exact (mapRawAtoms_decode promoteAtom gateBase c hValid).trans
    ((raw_decode_preimage basic (fun p : Baire×Baire => (decodeSource p.1,decodeBits p.2)) hValid).trans
      (congrArg _ hDec))

local instance : TopologicalSpace Atom := ⊥
local instance : DiscreteTopology Atom := ⟨rfl⟩

theorem promoteGate_continuous : Continuous promoteGate :=
  continuous_pi fun w=>(continuous_of_discreteTopology (f:=fun t : Atom⊕Bool=>t.map promoteAtom id)).comp
    (continuous_apply w)

theorem branchSyntax_own_continuous : Continuous branchSyntax := by
  have h (n : ℕ) : Continuous (fun T => stemLayer T n) := by
    apply continuous_join
    intro j
    apply continuous_leaf
    exact (continuous_of_discreteTopology (f := fun b : Bool =>
      if (wordAt j).length=n ∧ b=true then Atom.pre (wordAt j) else Atom.empty)).comp
        (continuous_apply (wordAt j))
  exact continuous_negate (continuous_join fun n=>continuous_negate (h n))

def widenedMiddle (M : Set (Tape×Tape)) : Set (Baire×Baire) :=
  (Prod.snd ⁻¹' Bits) ∩ {p | ((decodeSource p.1).2,decodeBits p.2)∈M}

noncomputable def twoGateSyntax (mid : Syntax GateAlphabet) (T S : TreeCode) : Syntax GateAlphabet :=
  both (leaf (Sum.inl none))
    (gateIf (promoteGate (branchSyntax T)) (promoteGate e0Syntax)
      (gateIf (promoteGate (branchSyntax S)) mid (promoteGate zeroSyntax)))

theorem twoGateSyntax_valid (mid : Syntax GateAlphabet) (hm : rawValid mid) (T S : TreeCode) :
    rawValid (twoGateSyntax mid T S) :=
  raw_valid_both (raw_valid_leaf _) (gateIf_valid
    (promoteGate_valid _ ((bounded_is_actual_valid basic _ 4 (branchSyntax_bounded T 0)).choose))
    (promoteGate_valid _ ((bounded_is_actual_valid basic _ 4 (e0Syntax_bounded 0)).choose))
    (gateIf_valid (promoteGate_valid _ ((bounded_is_actual_valid basic _ 4 (branchSyntax_bounded S 0)).choose))
      hm (promoteGate_valid _ ((bounded_is_actual_valid basic _ 3 (zeroSyntax_bounded 0)).choose))))

theorem twoGateSyntax_continuous (mid : Syntax GateAlphabet) :
    Continuous (fun p : TreeCode×TreeCode=>twoGateSyntax mid p.1 p.2) := by
  have h := promoteGate_continuous.comp branchSyntax_own_continuous
  exact continuous_both continuous_const (continuous_gateIf (h.comp continuous_fst) continuous_const
    (continuous_gateIf (h.comp continuous_snd) continuous_const continuous_const))

theorem twoGateSyntax_read (M : Set (Tape×Tape)) (mid : Syntax GateAlphabet) (hm : rawValid mid)
    (hM : decodeRoot gateBase mid hm=widenedMiddle M) (T S : TreeCode) :
    decodeRoot gateBase (twoGateSyntax mid T S) (twoGateSyntax_valid mid hm T S) =
      (Prod.snd ⁻¹' Bits) ∩
      (fun p : Baire×Baire=>(decodeSource p.1,decodeBits p.2)) ⁻¹'
        treeTwoGateField {a | OnBranch T a} {a | OnBranch S a} M := by
  have branchRead (R : TreeCode) :
      decodeRoot gateBase (promoteGate (branchSyntax R)) (promoteGate_valid _
        ((bounded_is_actual_valid basic _ 4 (branchSyntax_bounded R 0)).choose)) =
      {p : Baire×Baire | OnBranch R (decodeSource p.1).1} :=
    (promoteGate_bounded_read _ _ (branchSyntax_bounded R 0)).trans (by rw [eval_branchSyntax R 0]; rfl)
  have e0Read :
      decodeRoot gateBase (promoteGate e0Syntax)
        (promoteGate_valid _ ((bounded_is_actual_valid basic _ 4 (e0Syntax_bounded 0)).choose)) =
      {p : Baire×Baire | CubeTrace.E0 (decodeSource p.1).2 (decodeBits p.2)} := by
    rw [promoteGate_bounded_read _ _ (e0Syntax_bounded 0),eval_e0Syntax 0]
    ext p
    exact (TauCeti.eZero_iff.trans Filter.eventually_atTop).trans
      (CubeTrace.e0_iff_eventual _ _).symm
  have zeroRead :
      decodeRoot gateBase (promoteGate zeroSyntax)
        (promoteGate_valid _ ((bounded_is_actual_valid basic _ 3 (zeroSyntax_bounded 0)).choose)) =
      {p : Baire×Baire | decodeBits p.2=fun _=>false} :=
    (promoteGate_bounded_read _ _ (zeroSyntax_bounded 0)).trans (by rw [eval_zeroSyntax 0]; rfl)
  ext p
  change _ ↔ p.2∈Bits ∧ ((decodeSource p.1,decodeBits p.2)∈treeTwoGateField _ _ M)
  let hTValid := promoteGate_valid _ ((bounded_is_actual_valid basic _ 4 (branchSyntax_bounded T 0)).choose)
  let hSValid := promoteGate_valid _ ((bounded_is_actual_valid basic _ 4 (branchSyntax_bounded S 0)).choose)
  let hEValid := promoteGate_valid _ ((bounded_is_actual_valid basic _ 4 (e0Syntax_bounded 0)).choose)
  let hZValid := promoteGate_valid _ ((bounded_is_actual_valid basic _ 3 (zeroSyntax_bounded 0)).choose)
  let hInner := gateIf_valid hSValid hm hZValid
  unfold twoGateSyntax
  rw [decodeRoot_both gateBase _ _ (raw_valid_leaf _) (gateIf_valid hTValid hEValid hInner),
    decodeRoot_leaf,mem_inter_iff]
  change (p.2∈Bits ∧ _) ↔ _
  apply and_congr_right
  intro hb
  rw [gateIf_read gateBase hTValid hEValid hInner p,branchRead T,e0Read]
  by_cases hT : OnBranch T (decodeSource p.1).1
  · simp only [mem_ofPred_eq,ite_eq_left hT,treeTwoGateField,e0ClassField]
  · simp only [mem_ofPred_eq,ite_eq_right hT]
    rw [gateIf_read gateBase hSValid hm hZValid p,branchRead S,hM,zeroRead]
    by_cases hS : OnBranch S (decodeSource p.1).1 <;>
      simp [treeTwoGateField,hT,hS,widenedMiddle,hb]

#print axioms twoGateSyntax_continuous
#print axioms twoGateSyntax_read
end InvariantsUniversality.CompactIncompatibility.TreeLower

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.CompactRandomChoice
open InvariantsUniversality.HKLColoring (graphOf)
open InvariantsUniversality.Transport.SimultaneousImprovement (JointSection)
open scoped Classical ENNReal


/-- Replace a supported invariant Borel probability by an invariant point in a
compact bank of laws; the positive and negative signs are jointly analytic. -/
theorem analytic_raw_law_lift {P : Type u}
    [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    (WG : Set P) (E : P→Setoid Baire) (Field : P→Set (Baire×Baire))
    (Pos Neg : Set ((P×Baire)×Baire))
    (hPos : AnalyticSet Pos) (hNeg : AnalyticSet Neg)
    (hFieldAt : ∀ c x,JointSection (Field c) x={y | ((c,x),y)∈Pos})
    (hFieldBorel : ∀ c∈WG,MeasurableSet (Field c))
    (hSigns : ∀ c∈WG,∀ x y,((c,x),y)∈Neg ↔ ((c,x),y)∉Pos)
    (hFieldInv : ∀ c∈WG,∀ x y,E c x y→∀ z,((c,x),z)∈Pos ↔ ((c,y),z)∈Pos)
    (hGood : ∀ c∈WG,RawSectionGood Pos c) :
    ∃ L Lc : Set ((P×Baire)×Baire),
      AnalyticSet L ∧ AnalyticSet Lc ∧
      (∀ c∈WG,RawSectionGood L c) ∧
      (∀ c∈WG,∀ x b,((c,x),b)∈Lc ↔ ((c,x),b)∉L) ∧
      (∀ c∈WG,∀ x y,E c x y→∀ b,((c,x),b)∈L ↔ ((c,y),b)∈L) ∧
      (∀ c∈WG,HasInvariantRandomChoice (E c) (Field c) ↔ RawStrictChoice L (E c) c) := by
  let : PolishSpace (P×Baire) := by constructor
  let : PolishSpace ((P×Baire)×Baire) := by constructor
  let Z := ℕ→Set.Icc (0:ℝ) 1
  let : MetricSpace Baire := TopologicalSpace.metrizableSpaceMetric _
  let : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric _
  let : PolishSpace (Set.Icc (0:ℝ) 1) := isClosed_Icc.polishSpace
  let : PolishSpace Z := by constructor
  let : PolishSpace ((P×Baire)×Z) := by constructor
  obtain ⟨i,hi⟩ : ∃ i : Baire→Z, Topology.IsEmbedding i :=
    Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X:=Baire)
  have hiB : MeasurableEmbedding i := hi.continuous.measurable.measurableEmbedding hi.injective
  let : MetricSpace (ProbabilityMeasure Z) := TopologicalSpace.metrizableSpaceMetric _
  let : Nonempty (ProbabilityMeasure Z) := ⟨⟨Measure.dirac (fun _=>⟨0,by simp⟩),inferInstance⟩⟩
  obtain ⟨C⟩ := compact_answer_codes (ProbabilityMeasure Z)
  let castY : (P×Baire)×Baire→(P×Baire)×Z := Prod.map id i
  let H := castY '' Pos
  let N := castY '' Neg ∪ Prod.snd ⁻¹' (range i)ᶜ
  have hiC : Continuous castY := continuous_fst.prodMk (hi.continuous.comp continuous_snd)
  have hH : AnalyticSet H := hPos.image_of_continuous hiC
  have hOutside : MeasurableSet ((Prod.snd : (P×Baire)×Z→Z) ⁻¹' (range i)ᶜ) :=
    hiB.measurableSet_range.compl.preimage measurable_snd
  have hN : AnalyticSet N :=
    analytic_union_exact (hNeg.image_of_continuous hiC) hOutside.analyticSet
  have hAt (c : P) (x : Baire) : {y | ((c,x),y)∈H}=i '' {y | ((c,x),y)∈Pos} := by
    ext z
    constructor
    · rintro ⟨⟨cx,y⟩,hy,he⟩
      obtain ⟨rfl,hz⟩ := Prod.ext_iff.mp he
      exact ⟨y,hy,hz⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨((c,x),y),hy,rfl⟩
  have hNA (c : P) (hc : c∈WG) (x : Baire) (z : Z) :
      ((c,x),z)∈N ↔ ((c,x),z)∉H := by
    constructor
    · rintro (⟨⟨cx,y⟩,hy,he⟩ | hn) hZ
      · change (cx,i y)=((c,x),z) at he
        obtain ⟨rfl,hz'⟩ := Prod.ext_iff.mp he
        change i y=z at hz'
        rw [← hz'] at hZ
        have hz : i y∈i '' {y | ((c,x),y)∈Pos} := hAt c x ▸ hZ
        obtain ⟨b,hb,he'⟩ := hz
        exact (hSigns c hc x y).1 hy ((hi.injective he') ▸ hb)
      · have hz : z∈i '' {y | ((c,x),y)∈Pos} := hAt c x ▸ hZ
        exact hn (image_subset_range _ _ hz)
    · intro hn
      by_cases hR : z∈range i
      · obtain ⟨y,rfl⟩ := hR
        apply Or.inl
        refine ⟨((c,x),y),(hSigns c hc x y).2 (fun h=>hn ⟨((c,x),y),h,rfl⟩),rfl⟩
      · exact Or.inr hR
  let L := lawPositive C H
  let Lc := lawNegative C N
  have hLB : AnalyticSet L := lawPositive_analytic C H hH
  have hLcB : AnalyticSet Lc := lawNegative_analytic C N hN
  have hHB (c : P) (hc : c∈WG) (x : Baire) : MeasurableSet {y | ((c,x),y)∈H} := by
    rw [hAt c x]
    apply hiB.measurableSet_image'
    have hm : MeasurableSet (JointSection (Field c) x) :=
      (measurable_const.prodMk measurable_id : Measurable (fun y : Baire=>(x,y))) (hFieldBorel c hc)
    rw [hFieldAt c x] at hm
    exact hm
  have hLC (c : P) (hc : c∈WG) : RawSectionGood L c := by
    intro x
    obtain ⟨hn,K,hK⟩ := hGood c hc x
    have hm (n : ℕ) : IsCompact (i '' (K n : Set Baire)) :=
      (K n).isCompact.image hi.continuous
    have hs : IsSigmaCompact {y | ((c,x),y)∈H} := by
      rw [hAt c x,hK,Set.image_iUnion]
      exact isSigmaCompact_iUnion_of_isCompact _ hm
    have hne : ({y | ((c,x),y)∈H} : Set Z).Nonempty := by rw [hAt c x]; exact hn.image i
    let S := goodLawReads C {y | ((c,x),y)∈H} (ENNReal.ofReal (1/2))
    obtain ⟨D,hD,hEq⟩ := goodLawReads_isSigmaCompact C hs (ENNReal.ofReal (1/2))
    exact ⟨goodLawReads_nonempty C hne (by norm_num),fun n=>⟨D n,hD n⟩,hEq.symm⟩
  have hLS (c : P) (hc : c∈WG) (x b : Baire) :
      ((c,x),b)∈Lc ↔ ((c,x),b)∉L :=
    lawSigns_exact C H N (c,x) b (hHB c hc x) (hNA c hc x)
  have hLI (c : P) (hc : c∈WG) (x y : Baire) (e : E c x y) (b : Baire) :
      ((c,x),b)∈L ↔ ((c,y),b)∈L := by
    change b∈goodLawReads C {z | ((c,x),z)∈H} _ ↔ b∈goodLawReads C {z | ((c,y),z)∈H} _
    have he : {z | ((c,x),z)∈Pos} = {z | ((c,y),z)∈Pos} := Set.ext (hFieldInv c hc x y e)
    rw [hAt c x,hAt c y,he]
  refine ⟨L,Lc,hLB,hLcB,hLC,hLS,hLI,?_⟩
  intro c hc
  let S := embeddedField i (Field c)
  have hS : MeasurableSet S := embeddedField_borel i hiB _ (hFieldBorel c hc)
  have hSAt (x : Baire) : JointSection S x={y | ((c,x),y)∈H} :=
    (embeddedField_section _ _ _).trans
      ((congrArg (fun A : Set Baire=>i '' A) (hFieldAt c x)).trans (hAt c x).symm)
  have hSI (x y : Baire) (e : E c x y) : JointSection S x=JointSection S y := by
    have he : {z | ((c,x),z)∈Pos} = {z | ((c,y),z)∈Pos} := Set.ext (hFieldInv c hc x y e)
    rw [hSAt x,hSAt y,hAt c x,hAt c y,he]
  have hEmb := randomized_embed_iff i hiB (E c) (Field c) (hFieldBorel c hc)
  refine hEmb.symm.trans ((randomized_iff_goodLawRead C (E c) S hS hSI
    (Measure.dirac (fun _ : ℕ=> (⟨0,by simp⟩ : Set.Icc (0:ℝ) 1))) (ENNReal.ofReal (1/2)) (by norm_num)).trans ?_)
  unfold RawStrictChoice
  apply exists_congr
  intro f
  exact and_congr_right fun _=>and_congr_right fun _=>forall_congr' fun x=>by rw [hSAt x]; rfl

#print axioms analytic_raw_law_lift
end InvariantsUniversality.CompactIncompatibility.TreeLower


namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.CompactRandomChoice
open InvariantsUniversality.HKLColoring (graphOf)
open PairedSeparator OracleArithmetic
open scoped Classical ENNReal


theorem wellFormed_and_rawSectionGood_coanalytic {P : Type u}
    [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    (write : P→Baire) (read : Baire→P) (hWrite : Measurable write) (hRead : Measurable read)
    (hRound : LeftInverse read write)
    (WF : Set P) (hWF : AnalyticSet WFᶜ)
    (Pos Neg : Set ((P×Baire)×Baire)) (hPos : AnalyticSet Pos) (hNeg : AnalyticSet Neg)
    (hSigns : ∀ p∈WF,∀ x y,((p,x),y)∈Neg ↔ ((p,x),y)∉Pos) :
    AnalyticSet {p | ¬ (p∈WF ∧ RawSectionGood Pos p)} := by
  obtain ⟨bank,hB,hComplete⟩ := CompactEnvelope.analytic_field_compact_bank_with_fixed_catalog
    write read hWrite hRead hRound Pos Neg hPos hNeg
  have hA := notGoodCoveredField_analytic sepDecode digitBasic bank Neg digitBasic_borel hB hNeg Pos hPos
  have hSet : {p | ¬ (p∈WF ∧ RawSectionGood Pos p)} =
      WFᶜ ∪ (GoodCoveredField sepDecode digitBasic bank Neg Pos)ᶜ := by
    ext p
    simp only [mem_ofPred_eq,mem_union,mem_compl_iff]
    by_cases h : p∈WF
    · simp only [h,true_and,not_true_eq_false,false_or]
      exact not_congr ⟨hComplete _ (hSigns p h),
        goodCoveredField_sound sepDecode digitBasic bank Neg Pos p (hSigns p h)⟩
    · simp [h]
  rw [hSet]
  exact analytic_union_exact hWF hA

#print axioms wellFormed_and_rawSectionGood_coanalytic

variable {A : Type u} {B : Type v}
  (eTag : ℕ→A⊕Bool) (pTag : ℕ→B⊕Bool)
  (Ebase : A→Set (Baire×Baire)) (Pbase : B→Set (Baire×Baire))

def actualPairField (c : PairCode) : Set (Baire×Baire) :=
  {z | ((c,z.1),z.2)∈pairPositive pTag Pbase true}

def rawRandomPositivePairCodes : Set PairCode :=
  {c | c∈WellFormedPair eTag pTag Ebase Pbase ∧
    RawSectionGood (pairPositive pTag Pbase true) c ∧
    HasInvariantRandomChoice (actualPairSetoid eTag pTag Ebase Pbase c) (actualPairField pTag Pbase c)}

set_option maxHeartbeats 1200000 in
theorem rawRandomPositivePairCodes_coanalytic [Countable A] [Countable B]
    (hEbase : ∀ a,MeasurableSet (Ebase a)) (hPbase : ∀ a,MeasurableSet (Pbase a))
    (q : ℕ→Baire) (hq : DenseStemSchedule q) :
    AnalyticSet (rawRandomPositivePairCodes eTag pTag Ebase Pbase)ᶜ := by
  let P := PairCode
  let Pos := pairPositive pTag Pbase true
  let Neg := pairPositive pTag Pbase false
  let E := actualPairSetoid eTag pTag Ebase Pbase
  let W := WellFormedPair eTag pTag Ebase Pbase
  let WG : Set P := {c | c∈W ∧ RawSectionGood Pos c}
  let Graph := actualPairGraph eTag Ebase
  let : PolishSpace (Baire×Baire) := by constructor
  let : PolishSpace P := inferInstanceAs (PolishSpace (Baire×Baire))
  let : PolishSpace (P×Baire) := by constructor
  let : PolishSpace ((P×Baire)×Baire) := by constructor
  let : PolishSpace (P×(Baire×Baire)) := by constructor
  have hAP (b : Bool) : AnalyticSet (pairPositive pTag Pbase b) :=
    signed_test_analytic continuous_fst.fst.snd (continuous_fst.snd.prodMk continuous_snd) pTag Pbase hPbase b
  have hGraph : AnalyticSet Graph :=
    signed_test_analytic continuous_fst.fst continuous_snd eTag Ebase hEbase true
  have hWF : AnalyticSet Wᶜ := malformed_pair_analytic eTag pTag Ebase Pbase hEbase hPbase
  have hSigns (c : P) (hc : c∈W) (x y : Baire) :
      ((c,x),y)∈Neg ↔ ((c,x),y)∉Pos :=
    (truthNegative_iff Pbase hc.choose_spec.choose (x,y)).trans
      (not_congr (truthPositive_iff Pbase hc.choose_spec.choose (x,y)).symm)
  have hWGA : AnalyticSet WGᶜ :=
    wellFormed_and_rawSectionGood_coanalytic
      (fun c : P=>interleave c.1 c.2) (fun r=>(evenTape r,oddTape r))
      CompactEnvelope.interleave_continuous.measurable
      (CompactEnvelope.evenTape_continuous.prodMk CompactEnvelope.oddTape_continuous).measurable
      (fun c=>by simp) W hWF Pos Neg (hAP true) (hAP false) hSigns
  have hEval (c : P) (hc : c∈W) (x y : Baire) :
      E c x y ↔ (x,y)∈decodeAt Ebase (interpretTags eTag c.1) [] hc.choose := by
    have he : E c = actualPairSetoidValid eTag pTag Ebase Pbase c hc := by
      unfold E actualPairSetoid
      exact dite_eq_left hc
    have hd : actualPairSetoidValid eTag pTag Ebase Pbase c hc x y ↔
      (x,y)∈decodeAt Ebase (interpretTags eTag c.1) [] hc.choose := Iff.rfl
    exact he.symm ▸ hd
  have hE (c : P) (hc : c∈W) : MeasurableSet (graphOf (E c)) := by
    convert decodeAt_measurable Ebase hEbase hc.choose using 1
    ext z
    exact hEval c hc z.1 z.2
  have hGraphEval (c : P) (hc : c∈W) (x y : Baire) : (c,x,y)∈Graph ↔ E c x y :=
    (truthPositive_iff Ebase hc.choose (x,y)).trans (hEval c hc x y).symm
  have hFieldBorel (c : P) (hc : c∈W) : MeasurableSet (actualPairField pTag Pbase c) := by
    convert decodeAt_measurable Pbase hPbase hc.choose_spec.choose using 1
    ext z
    exact truthPositive_iff Pbase hc.choose_spec.choose z
  have hFieldInv (c : P) (hc : c∈W) (x y : Baire) (e : E c x y) (z : Baire) :
      ((c,x),z)∈Pos ↔ ((c,y),z)∈Pos :=
    (truthPositive_iff Pbase hc.choose_spec.choose (x,z)).trans
      ((hc.choose_spec.choose_spec.2 x y z ((hEval c hc x y).mp e)).trans
        (truthPositive_iff Pbase hc.choose_spec.choose (y,z)).symm)
  obtain ⟨L,Lc,hLB,hLcB,hLC,hLS,hLI,hIff⟩ := analytic_raw_law_lift WG E
    (actualPairField pTag Pbase) Pos Neg (hAP true) (hAP false) (fun _ _=>rfl)
    (fun c hc=>hFieldBorel c hc.1) (fun c hc=>hSigns c hc.1)
    (fun c hc=>hFieldInv c hc.1) (fun _ hc=>hc.2)
  have he : (rawRandomPositivePairCodes eTag pTag Ebase Pbase)ᶜ =
      {c : P | ¬ (c∈WG ∧ RawSectionGood L c ∧ RawStrictChoice L (E c) c)} := by
    ext c
    change ¬ (c∈W ∧ RawSectionGood Pos c ∧ HasInvariantRandomChoice (E c) (actualPairField pTag Pbase c)) ↔
      ¬ (c∈WG ∧ RawSectionGood L c ∧ RawStrictChoice L (E c) c)
    constructor
    · rintro h ⟨hw,_,hs⟩
      exact h ⟨hw.1,hw.2,(hIff c hw).2 hs⟩
    · rintro h ⟨hw,hG,hR⟩
      have hc : c∈WG := ⟨hw,hG⟩
      exact h ⟨hc,hLC c hc,(hIff c hc).1 hR⟩
  rw [he]
  exact raw_code_upper
    (fun c : P=>interleave c.1 c.2) (fun r=>(evenTape r,oddTape r))
    CompactEnvelope.interleave_continuous.measurable
    (CompactEnvelope.evenTape_continuous.prodMk CompactEnvelope.oddTape_continuous).measurable
    (fun c=>by simp) q hq WG hWGA E Graph hGraph L Lc hLB hLcB hLS
    (fun c hc=>hGraphEval c hc.1) (fun c hc=>hE c hc.1) hLI

#print axioms rawRandomPositivePairCodes_coanalytic
end InvariantsUniversality.CompactIncompatibility.TreeLower

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function Topology TopologicalSpace MeasureTheory
open InvariantsUniversality.CompactRandomChoice
open scoped Classical ENNReal

local instance : TopologicalSpace GateAlphabet := ⊥
local instance : DiscreteTopology GateAlphabet := ⟨rfl⟩

abbrev fixedRandomBairePairCodes :=
  rawRandomPositivePairCodes (completeTag decodePairTag) gateTag (completeBase widePairBasic) gateBase

def gateSourceIso : Baire≃ᵐTreeGateSource where
  toEquiv := ⟨decodeSource,encodeSource,encode_decodeSource,decode_encodeSource⟩
  measurable_toFun := decodeSource_continuous.measurable
  measurable_invFun := encodeSource_continuous.measurable

theorem treeGateRelation_eq_fixed : treeSourcedE0.comap gateSourceIso = fixedBaireRelation := by
  ext x y
  change ((decodeSource x).1=(decodeSource y).1 ∧ CubeTrace.E0 (decodeSource x).2 (decodeSource y).2) ↔
      ((decodeSource x).1=(decodeSource y).1 ∧ TauCeti.eZero (decodeSource x).2 (decodeSource y).2)
  exact and_congr_right fun _=>(CubeTrace.e0_iff_eventual _ _).trans
    ((TauCeti.eZero_iff.trans Filter.eventually_atTop)).symm

theorem widenedGateField_eq (G : Set (TreeGateSource×Cantor)) :
    (Prod.snd ⁻¹' Bits) ∩
      (fun p : Baire×Baire=>(decodeSource p.1,decodeBits p.2)) ⁻¹' G =
    embeddedField encodeBits (pulledField gateSourceIso G) := by
  ext ⟨x,z⟩
  constructor
  · rintro ⟨hz,hG⟩
    exact ⟨(x,decodeBits z),hG,Prod.ext rfl (encode_decodeBits hz)⟩
  · rintro ⟨⟨x',b⟩,hG,hEq⟩
    change (x',encodeBits b)=(x,z) at hEq
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hEq
    have hG' : (decodeSource x',b)∈G := hG
    exact ⟨encodeBits_into b,by simpa only [mem_preimage,decode_encodeBits] using hG'⟩

noncomputable def treeGatePairCode (mid : Syntax GateAlphabet) (T S : TreeCode) : PairCode :=
  (evenCode fixedRawPair,packGate (twoGateSyntax mid T S))

theorem treeGatePairCode_continuous (mid : Syntax GateAlphabet) :
    Continuous (fun t : TreeCode×TreeCode=>treeGatePairCode mid t.1 t.2) :=
  continuous_const.prodMk (packGate_continuous.comp (twoGateSyntax_continuous mid))

theorem treeGatePairCode_semantics
    (M : Set (Cantor×Cantor)) (hMI : ∀ x y,middleE0Setoid x y→
      Transport.SimultaneousImprovement.JointSection M x=Transport.SimultaneousImprovement.JointSection M y)
    (hMGood : ∀ x,(Transport.SimultaneousImprovement.JointSection M x).Nonempty ∧
      IsSigmaCompact (Transport.SimultaneousImprovement.JointSection M x))
    (mid : Syntax GateAlphabet) (hm : rawValid mid)
    (hMid : decodeRoot gateBase mid hm=widenedMiddle M)
    (T S : TreeCode) :
    let c := treeGatePairCode mid T S
    let E := actualPairSetoid (completeTag decodePairTag) gateTag (completeBase widePairBasic) gateBase
    let G := treeTwoGateField {a | OnBranch T a} {a | OnBranch S a} M
    c∈WellFormedPair (completeTag decodePairTag) gateTag (completeBase widePairBasic) gateBase ∧
    E c=fixedBaireRelation ∧
    actualPairField gateTag gateBase c=embeddedField encodeBits (pulledField gateSourceIso G) ∧
    RawSectionGood (pairPositive gateTag gateBase true) c := by
  intro c E G
  obtain ⟨hE0,hE'⟩ := widePairCode_decode
  obtain ⟨hE,hEven⟩ := evenCode_decode decodePairTag widePairBasic fixedRawPair hE0
  have hEOne : decodeAt (completeBase widePairBasic)
      (interpretTags (completeTag decodePairTag) c.1) [] hE={q | fixedBaireRelation q.1 q.2} :=
    hEven.trans hE'
  have hPG : interpretTags gateTag c.2=twoGateSyntax mid T S := packGate_interpret _
  have hPV : rawValid (interpretTags gateTag c.2) :=
    hPG.symm ▸ twoGateSyntax_valid mid hm T S
  have hPVG : decodeAt gateBase (interpretTags gateTag c.2) [] hPV =
      embeddedField encodeBits (pulledField gateSourceIso G) := by
    change decodeRoot gateBase (interpretTags gateTag c.2) hPV=_
    rw [decodeRoot_congr gateBase hPG hPV (twoGateSyntax_valid mid hm T S)]
    exact (twoGateSyntax_read M mid hm hMid T S).trans (widenedGateField_eq G)
  have hPInv (x y : Baire) (h : fixedBaireRelation x y) (z : Baire) :
      (x,z)∈embeddedField encodeBits (pulledField gateSourceIso G) ↔
      (y,z)∈embeddedField encodeBits (pulledField gateSourceIso G) := by
    change z∈Transport.SimultaneousImprovement.JointSection (embeddedField encodeBits (pulledField gateSourceIso G)) x ↔
      z∈Transport.SimultaneousImprovement.JointSection (embeddedField encodeBits (pulledField gateSourceIso G)) y
    rw [embeddedField_section,embeddedField_section]
    have hg : treeSourcedE0 (gateSourceIso x) (gateSourceIso y) := by
      change (treeSourcedE0.comap gateSourceIso) x y
      rwa [treeGateRelation_eq_fixed]
    have h' := treeTwoGate_inv {a | OnBranch T a} {a | OnBranch S a} M hMI
      (gateSourceIso x) (gateSourceIso y) hg
    change Transport.SimultaneousImprovement.JointSection (pulledField gateSourceIso G) x=
      Transport.SimultaneousImprovement.JointSection (pulledField gateSourceIso G) y at h'
    rw [h']
  have hWF : c∈WellFormedPair (completeTag decodePairTag) gateTag (completeBase widePairBasic) gateBase := by
    refine ⟨hE,hPV,?_ ,?_⟩
    · rw [hEOne]
      exact fixedBaireRelation.iseqv
    · intro x y z h
      rw [hPVG]
      rw [hEOne] at h
      exact hPInv x y h z
  have hActualE : E c=fixedBaireRelation := by
    have hEValid : E c=actualPairSetoidValid (completeTag decodePairTag) gateTag
        (completeBase widePairBasic) gateBase c hWF := by
      unfold E actualPairSetoid
      exact dite_eq_left hWF
    rw [hEValid]
    ext x y
    change (x,y)∈decodeAt (completeBase widePairBasic)
      (interpretTags (completeTag decodePairTag) c.1) [] hE ↔ _
    simp only [hEOne,mem_ofPred_eq]
  have hActualP : actualPairField gateTag gateBase c=
      embeddedField encodeBits (pulledField gateSourceIso G) := by
    rw [← hPVG]
    ext p
    exact truthPositive_iff gateBase hPV p
  refine ⟨hWF,hActualE,hActualP,fun x=>?_⟩
  have hS (x : Baire) : {z | ((c,x),z)∈pairPositive gateTag gateBase true} =
      encodeBits '' Transport.SimultaneousImprovement.JointSection G (gateSourceIso x) := by
    change Transport.SimultaneousImprovement.JointSection (actualPairField gateTag gateBase c) x=_
    rw [hActualP,embeddedField_section]
    rfl
  rw [hS x]
  obtain ⟨hNe,hCo⟩ := treeTwoGate_good {a | OnBranch T a} {a | OnBranch S a} M hMGood (gateSourceIso x)
  obtain ⟨K,hK,hEx⟩ := hCo
  refine ⟨hNe.image encodeBits,fun n=>⟨encodeBits '' K n,(hK n).image encodeBits_continuous⟩,?_⟩
  rw [← hEx,Set.image_iUnion]
  rfl

#print axioms treeGatePairCode_semantics

/-- Source/output transport changes the presentation, not either choice
property. This is independent of the serializer or any raw code validity. -/
theorem treeGate_choice_on_baire (M : Set (Cantor×Cantor))
    (hMB : MeasurableSet M) (hMR : HasInvariantRandomChoice middleE0Setoid M)
    (hMS : ¬HasInvariantStrictChoice middleE0Setoid M) (T S : TreeCode) :
    let G := treeTwoGateField {b | OnBranch T b} {b | OnBranch S b} M
    let F := embeddedField encodeBits (pulledField gateSourceIso G)
    (HasInvariantRandomChoice fixedBaireRelation F ↔ NoBranch T) ∧
    (HasInvariantStrictChoice fixedBaireRelation F ↔ NoBranch T ∧ NoBranch S) := by
  intro G F
  have heB : MeasurableEmbedding encodeBits := encodeBits_continuous.measurable.measurableEmbedding
    (fun x y h=>by simpa only [decode_encodeBits] using congrArg decodeBits h)
  have hGB : MeasurableSet G := treeTwoGate_borel _ _ (onBranch_borel _) (onBranch_borel _) M hMB
  have hGB' : MeasurableSet (pulledField gateSourceIso G) :=
    hGB.preimage ((gateSourceIso.measurable.comp measurable_fst).prodMk measurable_snd)
  have hN (U : TreeCode) : NoBranch U ↔ {b | OnBranch U b}=∅ := by
    rw [NoBranch,Set.eq_empty_iff_forall_notMem]
    simp only [not_exists,mem_ofPred_eq]
  constructor
  · change HasInvariantRandomChoice fixedBaireRelation
      (embeddedField encodeBits (pulledField gateSourceIso G)) ↔ NoBranch T
    rw [← treeGateRelation_eq_fixed]
    exact (randomized_embed_iff _ heB _ _ hGB').trans ((randomized_pullDomain_iff _ _ _).trans
      ((treeTwoGate_random_iff _ _ (onBranch_borel _) M hMR).trans (hN T).symm))
  · change HasInvariantStrictChoice fixedBaireRelation
      (embeddedField encodeBits (pulledField gateSourceIso G)) ↔ NoBranch T ∧ NoBranch S
    rw [← treeGateRelation_eq_fixed]
    exact (strictChoice_embed_iff _ heB _ _).trans ((strict_pullDomain_iff _ _ _).trans
      ((treeTwoGate_strict_iff _ _ M hMS).trans (and_congr (hN T).symm (hN S).symm)))

#print axioms treeGate_choice_on_baire

theorem gateCode_choice_tests (c : PairCode)
    (hWF : c∈WellFormedPair (completeTag decodePairTag) gateTag (completeBase widePairBasic) gateBase)
    (hGood : RawSectionGood (pairPositive gateTag gateBase true) c)
    (hE : actualPairSetoid (completeTag decodePairTag) gateTag
      (completeBase widePairBasic) gateBase c=fixedBaireRelation) :
    (c∈fixedRandomBairePairCodes ↔
      HasInvariantRandomChoice fixedBaireRelation (actualPairField gateTag gateBase c)) ∧
    (c∈fixedPositiveBairePairCodes ↔
      HasInvariantStrictChoice fixedBaireRelation (actualPairField gateTag gateBase c)) := by
  constructor
  · change (c∈WellFormedPair (completeTag decodePairTag) gateTag (completeBase widePairBasic) gateBase ∧
      RawSectionGood (pairPositive gateTag gateBase true) c ∧
      HasInvariantRandomChoice (actualPairSetoid (completeTag decodePairTag) gateTag
        (completeBase widePairBasic) gateBase c) (actualPairField gateTag gateBase c)) ↔ _
    rw [hE]
    exact ⟨fun h=>h.2.2,fun h=>⟨hWF,hGood,h⟩⟩
  · change (c∈WellFormedPair (completeTag decodePairTag) gateTag (completeBase widePairBasic) gateBase ∧
      RawSectionGood (pairPositive gateTag gateBase true) c ∧
      RawStrictChoice (pairPositive gateTag gateBase true)
        (actualPairSetoid (completeTag decodePairTag) gateTag (completeBase widePairBasic) gateBase c) c) ↔ _
    rw [hE]
    exact ⟨fun h=>h.2.2,fun h=>⟨hWF,hGood,h⟩⟩

#print axioms gateCode_choice_tests

theorem middle_has_gate_syntax (M : Set (Cantor×Cantor)) (hMB : MeasurableSet M) :
    ∃ mid : Syntax GateAlphabet, ∃ hm : rawValid mid, decodeRoot gateBase mid hm=widenedMiddle M := by
  have hW : MeasurableSet (widenedMiddle M) :=
    (Bits_closed.preimage continuous_snd).measurableSet.inter
      (((decodeSource_continuous.comp continuous_fst).snd.prodMk
        (decodeBits_continuous.comp continuous_snd)).measurable hMB)
  exact hasGateCode _ hW

#print axioms middle_has_gate_syntax

set_option maxHeartbeats 500000 in
theorem treeGate_reports (M : Set (Cantor×Cantor))
    (hMB : MeasurableSet M)
    (hMI : ∀ x y,middleE0Setoid x y→
      Transport.SimultaneousImprovement.JointSection M x=Transport.SimultaneousImprovement.JointSection M y)
    (hMG : ∀ x,(Transport.SimultaneousImprovement.JointSection M x).Nonempty ∧
      IsSigmaCompact (Transport.SimultaneousImprovement.JointSection M x))
    (hMR : HasInvariantRandomChoice middleE0Setoid M) (hMS : ¬HasInvariantStrictChoice middleE0Setoid M)
    (mid : Syntax GateAlphabet) (hm : rawValid mid) (hMid : decodeRoot gateBase mid hm=widenedMiddle M)
    (T S : TreeCode) :
    (treeGatePairCode mid T S∈fixedRandomBairePairCodes ↔ NoBranch T) ∧
    (treeGatePairCode mid T S∈fixedPositiveBairePairCodes ↔ NoBranch T ∧ NoBranch S) := by
  let c := treeGatePairCode mid T S
  obtain ⟨hWF,hE,hF,hGood⟩ := treeGatePairCode_semantics M hMI hMG mid hm hMid T S
  obtain ⟨hR,hP⟩ := gateCode_choice_tests c hWF hGood hE
  obtain ⟨hRT,hPT⟩ := treeGate_choice_on_baire M hMB hMR hMS T S
  have rF := congrArg (HasInvariantRandomChoice fixedBaireRelation) hF
  have sF := congrArg (HasInvariantStrictChoice fixedBaireRelation) hF
  exact ⟨hR.trans ((Iff.intro (Eq.mp rF) (Eq.mpr rF)).trans hRT),
    hP.trans ((Iff.intro (Eq.mp sF) (Eq.mpr sF)).trans hPT)⟩

#print axioms treeGate_reports

theorem joint_noBranch_readout {R P : Set PairCode} {e : Baire}
    (g : TreeCode×TreeCode→PairCode) (hg : Continuous g) (he : ∀ t,(g t).1=e)
    (h : ∀ t, ((g t)∈R ↔ NoBranch t.1) ∧ ((g t)∈P ↔ NoBranch t.1 ∧ NoBranch t.2))
    {A B : Set Baire} (hA : AnalyticSet Aᶜ) (hB : AnalyticSet Bᶜ) :
    ∃ f : Baire→PairCode, Continuous f ∧ (∀ a,(f a).1=e) ∧
      ∀ a, (a∈A ↔ f a∈R) ∧ (a∈A∩B ↔ f a∈P) := by
  obtain ⟨T,hT,hTC⟩ := noBranch_continuous_reduction hA
  obtain ⟨S,hS,hSC⟩ := noBranch_continuous_reduction hB
  exact ⟨fun a=>g ((T a).val,(S a).val),
    hg.comp ((continuous_subtype_val.comp hT).prodMk (continuous_subtype_val.comp hS)),
    fun a=>he ((T a).val,(S a).val),
    fun a=>⟨(hTC a).trans (h ((T a).val,(S a).val)).1.symm,
      (and_congr (hTC a) (hSC a)).trans (h ((T a).val,(S a).val)).2.symm⟩⟩

#print axioms joint_noBranch_readout

theorem fixedPair_joint_choice_hardness {A B : Set Baire}
    (hA : AnalyticSet Aᶜ) (hB : AnalyticSet Bᶜ) :
    ∃ f : Baire→PairCode, Continuous f ∧ (∀ a,(f a).1=evenCode fixedRawPair) ∧
      ∀ a, (a∈A ↔ f a∈fixedRandomBairePairCodes) ∧
        (a∈A∩B ↔ f a∈fixedPositiveBairePairCodes) := by
  obtain ⟨M,hMB,hMI,hMG,hMR,hMS⟩ := middle_seed_randomized_not_strict
  obtain ⟨mid,hm,hMid⟩ := middle_has_gate_syntax M hMB
  exact joint_noBranch_readout (fun t=>treeGatePairCode mid t.1 t.2)
    (treeGatePairCode_continuous mid) (fun _=>rfl)
    (fun t=>treeGate_reports M hMB hMI hMG hMR hMS mid hm hMid t.1 t.2) hA hB

#print axioms fixedPair_joint_choice_hardness
end InvariantsUniversality.CompactIncompatibility.TreeLower


namespace InvariantsUniversality.CompactRandomChoice
open Set Function MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.HKLColoring (graphOf)
open InvariantsUniversality.Transport.SimultaneousImprovement (JointSection)
open scoped Classical

abbrev strictChoiceCodes := fixedPositiveBairePairCodes
abbrev randomizedChoiceCodes := fixedRandomBairePairCodes
def randomizedOnlyCodes : Set PairCode := randomizedChoiceCodes \ strictChoiceCodes

/-- Exact §9.7.1, including the arbitrary source/output and moving
exhaustions in its ordinary part. Both code hardness assertions and
the difference assertion concern one fully generating raw pair syntax
on Baire space. -/
structure PrintedIntersectionNumbersChoice : Prop where
  ordinary :
    ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
      [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (E : Setoid X) (_hE : MeasurableSet (graphOf E))
      (S : Set (X×Y)) (_hS : MeasurableSet S) (_hN : ∀ x,(JointSection S x).Nonempty)
      (_hInv : ∀ x y,E x y→JointSection S x=JointSection S y)
      (K : ℕ→X→Compacts Y) (_hK : ∀ n,@Measurable X (Compacts Y) _ (borel _) (K n))
      (_hMono : ∀ x,Monotone (fun n=>(K n x : Set Y)))
      (_hEx : ∀ x,JointSection S x=⋃ j,(K j x : Set Y)),
      (KelleyCover E K 1 ↔ HasInvariantStrictChoice E S) ∧
      (KelleyCover E K 1 ↔ HasInvariantAtomKernel E S) ∧
      ∀ a : ℝ, 0<a→a<1→(KelleyCover E K a ↔ HasInvariantRandomChoice E S)
  strict_coanalytic : AnalyticSet strictChoiceCodesᶜ
  randomized_coanalytic : AnalyticSet randomizedChoiceCodesᶜ
  strict_complete : ∀ A : Set Baire, AnalyticSet Aᶜ →
    ∃ f : Baire→PairCode, Continuous f ∧ ∀ x,x∈A ↔ f x∈strictChoiceCodes
  randomized_complete : ∀ A : Set Baire, AnalyticSet Aᶜ →
    ∃ f : Baire→PairCode, Continuous f ∧ ∀ x,x∈A ↔ f x∈randomizedChoiceCodes
  difference_exact : ∃ A B : Set PairCode, AnalyticSet Aᶜ ∧ AnalyticSet Bᶜ ∧ randomizedOnlyCodes=A\B
  difference_complete : ∀ A B : Set Baire, AnalyticSet Aᶜ → AnalyticSet Bᶜ →
    ∃ f : Baire→PairCode, Continuous f ∧ ∀ x,x∈A\B ↔ f x∈randomizedOnlyCodes

theorem printed_theorem_9_7_1 : PrintedIntersectionNumbersChoice.{u,v} := by
  have hs : AnalyticSet strictChoiceCodesᶜ := fixed_hyperfinite_raw_positive_complete.1
  have hr : AnalyticSet randomizedChoiceCodesᶜ :=
    rawRandomPositivePairCodes_coanalytic (completeTag decodePairTag) (completeTag decodeWideTag)
      (completeBase widePairBasic) (completeBase wideFieldBasic)
      (completeBase_borel widePairBasic_borel) (completeBase_borel wideFieldBasic_borel)
      InvariantsUniversality.CompactIncompatibility.fixedLecomteSchedule
      InvariantsUniversality.CompactIncompatibility.fixedLecomteSchedule_dense
  have hu : AnalyticSet (univ : Set Baire)ᶜ := by
    simpa only [compl_univ] using (analyticSet_empty : AnalyticSet (∅ : Set Baire))
  refine ⟨?_,hs,hr,?_,?_,⟨randomizedChoiceCodes,strictChoiceCodes,hr,hs,rfl⟩,?_⟩
  · intro X Y _ _ _ _ _ _ E hE S hS hN hInv K hK hMono hEx
    exact printed_intersection_choice_ordinary E hE S hS hN hInv K hK hMono hEx
  · intro A hA
    obtain ⟨f,hf,_,hB⟩ := fixedPair_joint_choice_hardness hA hu
    exact ⟨f,hf,fun x=>by simpa only [inter_univ] using (hB x).2⟩
  · intro A hA
    obtain ⟨f,hf,_,hB⟩ := fixedPair_joint_choice_hardness hA hu
    exact ⟨f,hf,fun x=>(hB x).1⟩
  · intro A B hA hB
    obtain ⟨f,hf,_,hF⟩ := fixedPair_joint_choice_hardness hA hB
    refine ⟨f,hf,fun x=>?_⟩
    simp only [randomizedOnlyCodes,mem_sdiff,← (hF x).1,← (hF x).2,mem_inter_iff]
    tauto

#print axioms printed_theorem_9_7_1
end InvariantsUniversality.CompactRandomChoice