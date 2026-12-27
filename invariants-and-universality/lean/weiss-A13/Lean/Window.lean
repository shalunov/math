module

public import BorelProof.Clusters

/-!
Finite-window transfer. The rule is an explicit interface to the clopen
model argument. Edges are multiplied on the left. Observations move on
the right. There is no quotient measurable space in this argument.
-/

@[expose] public section
noncomputable section
namespace Weiss.Window

open Classical Set
open scoped Pointwise

variable {P : Type*} [Group P] {C : P → Type} {U : Set P} {k : ℕ}

abbrev Tape (C : P → Type) := (h : P) → P → C h

def shift (p : P) (w : Tape C) : Tape C := fun h r => w h (r*p)

def Legal (I V : Set P) (w : Tape C) :=
  ∀ h ∈ I, ∀ r ∈ V, h*r ∈ V → w h r ≠ w h (h*r)

def guard (U D F : Set P) := (F * (U*D)) * (U*D)⁻¹

/-- The output table depends on a finite rectangle. Any input satisfying
the finite local inequalities bounds all projected paths from the identity. -/
structure Rule (U : Set P) (C : P → Type) (k : ℕ) where
  I : Set P
  F : Set P
  D : Set P
  tags : I.Finite
  nonid : (1 : P) ∉ I
  readFin : F.Finite
  start : 1 ∈ F
  boundFin : D.Finite
  base : 1 ∈ D
  read : Tape C → Fin k
  same : ∀ w v, (∀ h ∈ I, ∀ r ∈ F, w h r = v h r) → read w = read v
  safe : ∀ w, Legal I (guard U D F) w →
    ∀ (i : Fin k) (p : P), Reach U {s : P | read (shift s w) = i} 1 p → p ∈ D

variable (R : Rule U C k)

def Rule.V := guard U R.D R.F

theorem Rule.finite (hu : Test U) : R.V.Finite :=
  (R.readFin.mul (hu.fin.mul R.boundFin)).mul (hu.fin.mul R.boundFin).inv

theorem Rule.pad (hu : Test U) : R.D ⊆ U*R.D := by
  intro p hp
  simpa using mul_mem_mul hu.one hp

theorem Rule.guard_mem {p r : P} (hr : r ∈ R.F * (U * R.D)) (hp : p ∈ U * R.D) :
    r*p⁻¹ ∈ R.V :=
  mul_mem_mul hr (mem_inv.mpr (by rwa [inv_inv]))

theorem Rule.one (hu : Test U) : (1 : P) ∈ R.V := by
  have t := R.pad hu R.base
  simpa using R.guard_mem (mul_mem_mul R.start t) t

variable {G X Z : Type*} [Group G] [MulAction G X]
  {S : Set G} {Y : Set X} {a : X → P → Z} {b : (h : P) → Z → C h}

def observe (a : X → P → Z) (b : (h : P) → Z → C h) (x : X) : Tape C :=
  fun h r => b h (a x r)

/-- Conditional on overlap consistency, escape from the model bound is
impossible. For every original reading s we retain its value at s*p⁻¹.
Taking s = 1 handles horizontal loops, regardless of path length. -/
theorem Rule.follow (hu : Test U)
    (agree : ∀ x ∈ Y, ∀ y ∈ Y, Step S x y → ∃ u ∈ U,
      ∀ r ∈ R.V, r*u ∈ R.V → a y r = a x (r*u))
    (proper : ∀ x ∈ Y, Legal R.I R.V (observe a b x))
    {i : Fin k} {x y : X}
    (path : Reach S {z | z ∈ Y ∧ R.read (observe a b z) = i} x y) :
    ∃ p ∈ R.D, a y p⁻¹ = a x 1 := by
  let w := observe a b x
  let L := {s : P | R.read (shift s w) = i}
  have ok : ∀ p, Reach U L 1 p → p ∈ R.D :=
    R.safe w (proper _ path.left.1) i
  have inside : ∃ p, Reach U L 1 p ∧
      ∀ s ∈ R.F * (U * R.D), a y (s*p⁻¹) = a x s := by
    induction path with
    | refl hx =>
      refine ⟨1, .refl ?_, fun s _ => by simp⟩
      change R.read (shift 1 w) = i
      have e : shift 1 w = w := by funext h r; simp [shift]
      rw [e]
      exact hx.2
    | @tail y z pre edge hz ih =>
      obtain ⟨p,route,save⟩ := ih
      obtain ⟨u,hu',matchAt⟩ := agree y pre.right.1 z hz.1 edge
      have hp := ok p route
      have hup : u*p ∈ U * R.D := mul_mem_mul hu' hp
      have same : ∀ s ∈ R.F * (U * R.D), a z (s*(u*p)⁻¹) = a x s := by
        intro s hs
        have e : s*(u*p)⁻¹*u = s*p⁻¹ := by group
        rw [matchAt _ (R.guard_mem hs hup) (by rw [e]; exact R.guard_mem hs (R.pad hu hp)), e]
        exact save _ hs
      refine ⟨u*p, .tail route ⟨u,hu',rfl⟩ ?_, same⟩
      change R.read (shift (u*p) w) = i
      refine (R.same _ (observe a b z) ?_).trans hz.2
      intro h _ r hr
      have e := same _ (mul_mem_mul hr hup)
      rw [mul_inv_cancel_right] at e
      exact congrArg (b h) e.symm
  obtain ⟨p,hp,save⟩ := inside
  refine ⟨p,ok _ hp,?_⟩
  simpa using save _ (mul_mem_mul R.start (R.pad hu R.base))

end Weiss.Window
end
end
