module

public import RepairPhysical
public import RepairCosts
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Basic

@[expose] public section


/-! Basis permutations for a coherent distributed query. All laboratories
share only the address in the computational basis, not copies of an unknown
quantum state. On an entangled address the linear extension creates entangled
copies. The address wires are returned with the swaps undone. -/
open Matrix Finset
noncomputable section
namespace Marginal.Routing
variable {A : Type} [DecidableEq A] {S : Finset A} {L : Type}
  {D : L → Type} [∀ p, Zero (D p)]

def share (a : Option S) (copies : L → Option S) : L → Option S :=
  fun p => Equiv.swap none a (copies p)

lemma share_clean (a : Option S) :
    share a (fun _ : L => none) = (fun _ => a) := by
  funext p; simp [share]

lemma unshare (a : Option S) (copies : L → Option S) : share a (share a copies) = copies := by
  funext p; simp [share]

def switch {E : Type} (a : Option S) (u : (A → E) × E) : (A → E) × E :=
  match a with
  | none => u
  | some i => (Function.update u.1 i.val u.2,u.1 i.val)

lemma switch_twice {E : Type} (a : Option S) (u : (A → E) × E) : switch a (switch a u) = u := by
  cases a with
  | none => rfl
  | some i => simp [switch]

/-- One controlled switch per party, using only its local registers. -/
def distributed (copies : L → Option S) (u : (A → ∀ p, D p) × (∀ p, D p)) :
    (A → ∀ p, D p) × (∀ p, D p) :=
  ((fun i p => (switch (copies p) (fun j => u.1 j p,u.2 p)).1 i),
   (fun p => (switch (copies p) (fun j => u.1 j p,u.2 p)).2))

lemma distributed_switch (a : Option S) (u : (A → ∀ p, D p) × (∀ p, D p)) :
    distributed (share a (fun _ => none)) u = switch a u := by
  rw [share_clean]
  cases a with
  | none => rfl
  | some i =>
    apply Prod.ext
    · funext j p
      by_cases h : j = i.val <;> simp [distributed,switch,h]
    · rfl

variable {E : Type} [Zero E] [Fintype E]
def enter (a : Option S) (x : A → E) := switch a (x,0)
def loaded (a : Option S) (T : Matrix E E ℂ) (y x : A → E) : ℂ := by
  classical
  exact if (enter a y).1 = (enter a x).1 then T (enter a y).2 (enter a x).2 else 0

lemma port_restored (i : S) (x : A → E) (z : E) :
    switch (some i) ((enter (some i) x).1,z) = (Function.update x i.val z,0) := by
  simp [enter,switch]

lemma same_except (i : A) (y x : A → E) :
    Function.update y i 0 = Function.update x i 0 ↔ Function.update y i (x i) = x := by
  constructor
  · intro h
    have hh := congrArg (fun g : A → E => Function.update g i (x i)) h
    simpa using hh
  · intro h
    have hh := congrArg (fun g : A → E => Function.update g i 0) h
    simpa using hh

variable [Fintype A] [DecidableEq E]
lemma port_action (i : S) (T : Matrix E E ℂ) (y x : A → E) :
    loaded (some i) T y x =
      ∑ z, if Function.update y i.val z = x then T (y i.val) z else 0 := by
  classical
  rw [Finset.sum_eq_single (x i.val)]
  · simp [loaded,enter,switch,same_except]
  · intro z _ hz
    apply if_neg
    intro e
    exact hz (by simpa using congrFun e i.val)
  · simp

lemma dummy_action (T : Matrix E E ℂ) (y x : A → E) :
    loaded (none : Option S) T y x = if y=x then T 0 0 else 0 := by
  classical
  by_cases he : y=x <;> simp [loaded,enter,switch,he]

/-- The address and one site travel out and back in every search query.
The final measured address is classical. Reset uses one further site
round trip. The worst case charges even the referee's own wires. -/
def traffic (parties digits s : ℕ) :=
  parties * (2*(2*level s+1+digits)*queries s + 2*digits)

lemma traffic_le (parties digits s : ℕ) :
    traffic parties digits s ≤ 4*parties*(digits+1) * cost s := by
  have hq : 1 ≤ queries s := Nat.one_le_iff_ne_zero.mpr (by unfold queries; positivity)
  have hh : 2*digits ≤ 2*digits*queries s := Nat.le_mul_of_pos_right _ hq
  unfold traffic cost
  calc
    _ ≤ parties * (2*(2*level s+1+digits)*queries s + 2*digits*queries s) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hh _)
    _ ≤ _ := by
      have h : parties*digits*level s*queries s ≥ 0 := Nat.zero_le _
      nlinarith only [h, Nat.zero_le (parties * queries s)]

#print axioms distributed_switch
#print axioms port_action
#print axioms traffic_le
end Marginal.Routing
end
