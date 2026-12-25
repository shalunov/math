import PID.Types
import Mathlib.LinearAlgebra.Multilinear.DirectSum

/-!
# Combining guesses for a many-sorted host

Use the direct sum of the guessed modules separately at each sort.
A constant tuple of summand indices uses its own operation, and mixed
tuples give zero. Positive arity distinguishes different constant tuples.
-/

namespace PIDVariant
noncomputable section
open scoped DirectSum Cardinal Classical
universe u
variable {R : Type u} [CommRing R] {P : Signature.{u}}
  {a b c : Cardinal.{u}} {I : Type u}

theorem PureReceives.trans {A : Tensors R P a} {H : Tensors R P b} {G : Tensors R P c}
    (h : PureReceives A H) (k : PureReceives H G) : PureReceives A G := by
  obtain ⟨e, he, h₁⟩ := h
  obtain ⟨g, hg, h₂⟩ := k
  refine ⟨fun s => (g s).comp (e s), fun s => (hg s).comp (he s), fun f x => ?_⟩
  simpa only [LinearMap.comp_apply, h₁] using h₂ f (fun i => e (P.input f i) (x i))

theorem direct_sum_card_le (hb : ℵ₀ ≤ b) (hi : #I ≤ b)
    (X : I → Type u) [∀ i, AddCommGroup (X i)] (hX : ∀ i, #(X i) ≤ b) :
    #(⨁ i : I, X i) ≤ b := by
  have hSigma : #(Σ i, X i) ≤ b := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ : I => b) hX).trans ?_
    rw [Cardinal.sum_const']
    exact (mul_le_mul' hi le_rfl).trans_eq (Cardinal.mul_eq_self hb)
  let g (t : Σ i, X i) := DirectSum.of X t.1 t.2
  let F (l : List (Σ i, X i)) := (l.map g).sum
  have hs : Function.Surjective F := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨[], by simp [F]⟩
    | of i x => exact ⟨[⟨i, x⟩], by simp [F, g]⟩
    | add x y hx hy =>
      obtain ⟨l, rfl⟩ := hx
      obtain ⟨m, rfl⟩ := hy
      exact ⟨l ++ m, by simp [F]⟩
  exact (Cardinal.mk_le_of_surjective hs).trans
    ((Cardinal.mk_list_le_max _).trans (max_le hb hSigma))

namespace Aggregate
variable (hosts : I → Tensors R P b)

abbrev Carrier (s : P.sorts) := ⨁ i : I, (hosts i).X s

def inc (i : I) (s : P.sorts) : (hosts i).X s →ₗ[R] Carrier hosts s :=
  DirectSum.lof R I (fun j => (hosts j).X s) i

theorem inc_pure (i : I) (s : P.sorts) : PureLinearEmbedding (inc hosts i s) :=
  pure_of_leftInverse _ (DirectSum.component R I (fun j => (hosts j).X s) i)
    (fun _ => DirectSum.component.lof_self R _ _)

abbrev Block (f : P.Sym) (p : Fin (P.arity f) → I) :=
  MultilinearMap R (fun j => (hosts (p j)).X (P.input f j)) (Carrier hosts (P.output f))

def block (f : P.Sym) (p : Fin (P.arity f) → I) : Block hosts f p :=
  let i := p ⟨0, P.positive f⟩
  if h : (fun _ => i) = p then
    cast (congrArg (Block hosts f) h) ((inc hosts i (P.output f)).compMultilinearMap
      ((hosts i).op f))
  else 0

theorem block_const (f : P.Sym) (i : I) :
    block hosts f (fun _ => i) =
      (inc hosts i (P.output f)).compMultilinearMap ((hosts i).op f) := by
  simp [block]

def op (f : P.Sym) :
    MultilinearMap R (fun j => Carrier hosts (P.input f j)) (Carrier hosts (P.output f)) :=
  MultilinearMap.fromDirectSumEquiv
    (M := fun j i => (hosts i).X (P.input f j)) (block hosts f)

theorem op_inc (f : P.Sym) (i : I) (x : ∀ j, (hosts i).X (P.input f j)) :
    op hosts f (fun j => inc hosts i (P.input f j) (x j)) =
      inc hosts i (P.output f) ((hosts i).op f x) := by
  have h := MultilinearMap.fromDirectSumEquiv_lof
    (R := R) (M' := Carrier hosts (P.output f)) (κ := fun _ : Fin (P.arity f) => I)
    (M := fun j i => (hosts i).X (P.input f j)) (block hosts f) (fun _ => i) x
  rw [block_const] at h
  exact h

end Aggregate

theorem aggregate_hosts (hb : ℵ₀ ≤ b) {I : Type u} (hi : #I ≤ b)
    (hosts : I → Tensors R P b) :
    ∃ H : Tensors R P b, ∀ i, PureReceives (hosts i) H := by
  let H : Tensors R P b := {
    X := Aggregate.Carrier hosts
    size := fun s => direct_sum_card_le hb hi (fun i => (hosts i).X s)
      (fun i => (hosts i).size s)
    op := Aggregate.op hosts }
  exact ⟨H, fun i => ⟨Aggregate.inc hosts i, Aggregate.inc_pure hosts i,
    fun f => Aggregate.op_inc hosts f i⟩⟩

#print axioms PureReceives.trans
#print axioms aggregate_hosts

end
end PIDVariant
