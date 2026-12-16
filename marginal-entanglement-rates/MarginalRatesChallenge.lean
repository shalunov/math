module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Prod

@[expose] public section

/-! Operators, local actions and partial traces for finite registers. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed

abbrev Op (X : Type) := Matrix X X ℂ
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def prob (ρ : Op X) (E : Op X) : ℝ := (Matrix.trace (ρ * E)).re
def close (ρ σ : Op X) (ε : ℝ) := ∀ E : Op X, 0 ≤ E → E ≤ 1 → |prob ρ E - prob σ E| ≤ ε
def pure (v : X → ℂ) : Op X := Matrix.of fun a b => v a * star (v b)
def substate (K : Matrix Y X ℂ) (ρ : Op X) := K * ρ * Kᴴ
def State (ρ : Op X) := 0 ≤ ρ ∧ prob ρ 1 = 1
def UnitVec (v : X → ℂ) : Prop := ∑ i,star (v i)*v i=1
def relabel (e : X ≃ Y) (M : Op Y) : Op X := M.submatrix e e

variable {L : Type} [Fintype L] [DecidableEq L]
  {D E : L → Type} [∀ p, Fintype (D p)] [∀ p, DecidableEq (D p)]
  [∀ p, Fintype (E p)] [∀ p, DecidableEq (E p)]

abbrev Product (D : L → Type) := ∀ p, D p

def tensor (S : ∀ p, Matrix (D p) (E p) ℂ) : Matrix (Product D) (Product E) ℂ :=
  Matrix.of fun r t => ∏ p, S p (r p) (t p)

abbrev Others (D : L → Type) (i : L) := ∀ j : { j : L // j≠i }, D j

def scopedOp (i : L) (M : Op (D i)) : ∀ j, Op (D j) :=
  Function.update (fun j => 1 : ∀ j, Op (D j)) i M

def act (i : L) (M : Op (D i)) : Op (Product D) := tensor (scopedOp (D:=D) i M)

def insertAt (i : L) (r : Others D i) (a : D i) := (Equiv.piSplitAt i D).symm (a,r)

def marginal (i : L) (ρ : Op (Product D)) : Op (D i) :=
  ∑ r : Others D i, ρ.submatrix (insertAt i r) (insertAt i r)

end Marginal.Seed
end

noncomputable section
namespace Marginal.Seed
variable {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]

def repeated (A : Type) [Fintype A] (v : X → ℂ) (x : A → X) := ∏ i, v (x i)
def site (i : A) (E : Op X) : Op (A → X) := act (D:=fun _ => X) i E
def defects (v : X → ℂ) (ρ : Op (A → X)) := ∑ i : A, (1-prob ρ (site i (pure v)))

end Marginal.Seed
end


/-! Independent Challenge: operational definitions and exact endpoint statements. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  {v : X → ℂ}

abbrev Source (X : Type) :=
  ∀ (A : Type) [Fintype A] [DecidableEq A], ℕ → Op (A → X) → Prop

structure Run (S : Source X) where
  A : Type
  [fin : Fintype A]
  [dec : DecidableEq A]
  [inh : Nonempty A]
  n : ℕ
  positive : 0<n
  ρ : Op (A → X)
  state : State ρ
  available : S A n ρ

attribute [instance] Run.fin Run.dec Run.inh

variable {S : Source X} {r : ℝ}

def AtRate (S : Source X) (r : ℝ) (good : Run S → ℝ → Prop) :=
  ∀ ε : ℝ, 0<ε → ∀ η : ℝ, 0<η → ∃ z : Run S,
    (r-η)*z.n < Fintype.card z.A ∧ good z ε

def defectRate (S : Source X) (v : X → ℂ) (r : ℝ) :=
  AtRate S r (fun z ε => defects v z.ρ ≤ ε*Fintype.card z.A)

def averageRate (S : Source X) (v : X → ℂ) (r : ℝ) :=
  AtRate S r (fun z ε => ∃ e : z.A → ℝ, (∑ i, e i) ≤ ε*Fintype.card z.A ∧
    ∀ i, close (marginal (D:=fun _ => X) i z.ρ) (pure v) (e i))

def marginalRate (S : Source X) (v : X → ℂ) (r : ℝ) :=
  AtRate S r (fun z ε => ∀ i, close (marginal (D:=fun _ => X) i z.ρ) (pure v) ε)

def jointRate (S : Source X) (v : X → ℂ) (r : ℝ) :=
  AtRate S r (fun z ε => close z.ρ (pure (repeated z.A v)) ε)

end Marginal.Seed
end

/-! Finite classical transcripts on arbitrary finite laboratory systems.
Every laboratory makes a local instrument. Outcomes are sent classically
and can choose the continuation. Instrument branches are never normalized
in isolation. A finer Kraus label can be ignored by the continuation. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Trees
open Marginal.Seed
variable {L : Type} [Fintype L] [DecidableEq L]

structure Regs (L : Type) where
  dim : L → Type
  [fin : ∀ i, Fintype (dim i)]
  [dec : ∀ i, DecidableEq (dim i)]
attribute [instance] Regs.fin Regs.dec

abbrev Sys (X : Regs L) := Product X.dim
abbrev Out (X Y : Regs L) := Op (Sys X) → Op (Sys Y)
structure Round (X Z : Regs L) where
  labels : Regs L
  M : ∀ i, labels.dim i → Matrix (Z.dim i) (X.dim i) ℂ
  tp : ∀ i, ∑ h, (M i h)ᴴ * M i h = 1

variable {X Y Z : Regs L}

def branchOf (R : Round X Z) (h : Sys R.labels) :=
  tensor (D:=Z.dim) (E:=X.dim) (fun i => R.M i (h i))

def announce (R : Round X Z) (C : Sys R.labels → Out Z Y) : Out X Y :=
  fun ρ => ∑ h, C h (substate (branchOf R h) ρ)

inductive Dialogue : (X Y : Regs L) → Out X Y → Prop where
  | halt (X : Regs L) : Dialogue X X id
  | send {X Y Z : Regs L} (R : Round X Z) (C : Sys R.labels → Out Z Y) :
      (∀ h, Dialogue Z Y (C h)) → Dialogue X Y (announce R C)

variable {U D : L → Type} [∀ i,Fintype (U i)] [∀ i,DecidableEq (U i)]
    [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]

def arrays (D : L → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    (A : Type) [Fintype A] [DecidableEq A] : Regs L :=
  ⟨fun i => A → D i⟩

def order (D : L → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
    (A : Type) [Fintype A] [DecidableEq A] : (A → Product D) ≃ Sys (arrays D A) where
  toFun x i a := x a i
  invFun x a i := x i a
  left_inv _ := rfl
  right_inv _ := rfl

def independently (ρ : Op (Product U)) (n : ℕ) : Op (Sys (arrays U (Fin n))) :=
  relabel (order U (Fin n)).symm (tensor (D:=fun _ : Fin n => Product U) (fun _ => ρ))

def native (ρ : Op (Product U)) (D : L → Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] :
    Source (Product D) := fun A _ _ n ω =>
  ∃ F : Out (arrays U (Fin n)) (arrays D A),
    Dialogue _ _ F ∧ ω = relabel (order D A) (F (independently ρ n))

variable {L : Type} [Fintype L] [DecidableEq L]
  {D : L → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {U : L → Type} [∀ i,Fintype (U i)] [∀ i,DecidableEq (U i)]
  {v : Product D → ℂ} {ρ : Op (Product U)} {r : ℝ}

def allJointRate (S : Source (Product D)) (v : Product D → ℂ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ η : ℝ, 0<η → ∃ N : ℕ, ∀ n ≥ N, ∃ z : Run S,
    z.n=n ∧ (r-η)*n < Fintype.card z.A ∧ close z.ρ (pure (repeated z.A v)) ε

theorem pure_target_rates (hρ : State ρ) (hv : UnitVec v) (r : ℝ) :
    (averageRate (native ρ D) v r ↔ jointRate (native ρ D) v r) ∧
    (marginalRate (native ρ D) v r ↔ jointRate (native ρ D) v r) ∧
    (defectRate (native ρ D) v r ↔ jointRate (native ρ D) v r) := by

  sorry

theorem pure_target_all_lengths (hρ : State ρ) (hv : UnitVec v) (r : ℝ) :
    defectRate (native ρ D) v r ↔ allJointRate (native ρ D) v r := by

  sorry

end Marginal.Trees
end
