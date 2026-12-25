import Weak

open Set Filter Function Cardinal
open InvariantsUniversality.HomogeneousHost
namespace Pins
universe u x

/-- Keep the changed underlying standard Borel space at every step. -/
structure BorelBase where
  X : Type x
  [ms : MeasurableSpace X]
  [sb : StandardBorelSpace X]
  rel : Setoid X
  graph : MeasurableSet {p : X × X | rel.r p.1 p.2}

attribute [instance] BorelBase.ms BorelBase.sb

def BorelBase.next (B : BorelBase.{x}) : BorelBase.{x} :=
  ⟨ℕ → B.X,jump B.rel,meas_jump B.rel B.graph⟩

def BorelBase.iter (B : BorelBase.{x}) : ℕ → BorelBase.{x}
  | 0 => B
  | n + 1 => (B.iter n).next

theorem BorelBase.iter_infinite (B : BorelBase.{x}) (hv : ℵ₀ ≤ vCard.{u,x} B.rel) (n : ℕ) :
    ℵ₀ ≤ vCard.{u,x} (B.iter n).rel := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    change ℵ₀ ≤ vCard.{u,x} (jump (B.iter n).rel)
    rw [(exact_growth (B.iter n).graph ih).1]
    exact ih.trans (cantor _).le

theorem BorelBase.iter_gap (B : BorelBase.{x}) (hv : ℵ₀ ≤ vCard.{u,x} B.rel) (n : ℕ) :
    uCard.{u,x} (B.iter (n+1)).rel < vCard.{u,x} (B.iter (n+1)).rel := by
  have e := exact_growth (B.iter n).graph (B.iter_infinite hv n)
  change uCard.{u,x} (jump (B.iter n).rel) < vCard.{u,x} (jump (B.iter n).rel)
  rw [e.1,e.2.1]
  exact cantor _

variable {X : Type x} [MeasurableSpace X] [StandardBorelSpace X] {F : Setoid X}

def iterateJump (F : Setoid X) (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (n : ℕ) := (BorelBase.mk X F mF).iter n

theorem iterate_failure (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (inf : Infinite (Quotient F)) (n : ℕ) (hn : 2 ≤ n) :
    ¬ BorelHostArrow (iterateJump F mF n).rel (iterateJump F mF n).rel := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm]
  let B := BorelBase.mk X F mF
  have hv : ℵ₀ ≤ vCard.{x,x} B.rel := infinite_virtual mF inf
  exact weak_failure (B.iter (m+1)).graph (B.iter_gap hv m)

/-- The example in the last two lines of the printed proof, using
the section's unrestricted jump of equality of bit reals. -/
theorem equality_jump_cost :
    uCard.{u,0} (jump (Setoid.ker (id : (ℕ → Bool) → (ℕ → Bool)))) =
      2 ^ (ℵ₀ : Cardinal.{u}) := by
  let E := Setoid.ker (id : (ℕ → Bool) → (ℕ → Bool))
  have mE : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | E.r p.1 p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hv : ℵ₀ ≤ vCard.{u,0} E := by
    rw [equality_virtual]
    exact (cantor _).le
  exact (exact_growth mE hv).2.1.trans equality_virtual

end Pins
#print axioms Pins.BorelBase.iter_gap
#print axioms Pins.iterate_failure
#print axioms Pins.equality_jump_cost
