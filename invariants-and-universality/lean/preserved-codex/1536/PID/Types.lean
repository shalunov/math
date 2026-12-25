import PID.Smith
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Native many-sorted signatures and universality numbers. Every sort carries
its own structure, and each embedding uses one map per sort throughout. -/

open scoped Cardinal
universe u
namespace PIDVariant
noncomputable section

structure Signature where
  sorts : Type u
  Sym : Type u
  arity : Sym → ℕ
  positive : ∀ f, 0 < arity f
  input : (f : Sym) → Fin (arity f) → sorts
  output : Sym → sorts

structure Sets (P : Signature.{u}) (a : Cardinal.{u}) where
  X : P.sorts → Type u
  size : ∀ s, #(X s) ≤ a
  inh : ∀ s, Nonempty (X s)
  op : ∀ f : P.Sym, (∀ i, X (P.input f i)) → X (P.output f)

structure Tensors (R : Type u) [CommRing R] (P : Signature.{u}) (a : Cardinal.{u}) where
  X : P.sorts → Type u
  size : ∀ s, #(X s) ≤ a
  [add : ∀ s, AddCommGroup (X s)]
  [modR : ∀ s, Module R (X s)]
  op : ∀ f : P.Sym, MultilinearMap R (fun i => X (P.input f i)) (X (P.output f))

attribute [instance] Tensors.add Tensors.modR

variable {R : Type u} [CommRing R] {P : Signature.{u}} {a b q : Cardinal.{u}}

def SetReceives (A : Sets P a) (H : Sets P b) : Prop :=
  ∃ e : ∀ s, A.X s ↪ H.X s, ∀ f x,
    H.op f (fun i => e (P.input f i) (x i)) = e (P.output f) (A.op f x)

def TensorReceives (A : Tensors R P a) (H : Tensors R P b) : Prop :=
  ∃ e : ∀ s, A.X s →ₗ[R] H.X s, (∀ s, Function.Injective (e s)) ∧ ∀ f x,
    H.op f (fun i => e (P.input f i) (x i)) = e (P.output f) (A.op f x)

def PureReceives (A : Tensors R P a) (H : Tensors R P b) : Prop :=
  ∃ e : ∀ s, A.X s →ₗ[R] H.X s, (∀ s, PureLinearEmbedding (e s)) ∧ ∀ f x,
    H.op f (fun i => e (P.input f i) (x i)) = e (P.output f) (A.op f x)

theorem PureReceives.toOrdinary {A : Tensors R P a} {H : Tensors R P b}
    (h : PureReceives A H) : TensorReceives A H := by
  obtain ⟨e, he, hm⟩ := h
  exact ⟨e, fun s => (he s).1, hm⟩

def SetCover (P : Signature.{u}) (a b q : Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (_ : #I ≤ q) (host : I → Sets P b),
    ∀ A : Sets P a, ∃ i, SetReceives A (host i)

def TensorCover (R : Type u) [CommRing R] (P : Signature.{u}) (a b q : Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (_ : #I ≤ q) (host : I → Tensors R P b),
    ∀ A : Tensors R P a, ∃ i, TensorReceives A (host i)

def PureCover (R : Type u) [CommRing R] (P : Signature.{u}) (a b q : Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (_ : #I ≤ q) (host : I → Tensors R P b),
    ∀ A : Tensors R P a, ∃ i, PureReceives A (host i)

theorem PureCover.toOrdinary (h : PureCover R P a b q) : TensorCover R P a b q := by
  obtain ⟨I, hi, host, hh⟩ := h
  refine ⟨I, hi, host, fun A => ?_⟩
  obtain ⟨i, he⟩ := hh A
  exact ⟨i, he.toOrdinary⟩

def SetNumber (P : Signature.{u}) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | SetCover P a b q}

def TensorNumber (R : Type u) [CommRing R] (P : Signature.{u}) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | TensorCover R P a b q}

def PureNumber (R : Type u) [CommRing R] (P : Signature.{u}) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | PureCover R P a b q}

#print axioms PureCover.toOrdinary
end
end PIDVariant
