import FirstJump.Internal.Estimates.Comparison
import FirstJump.Internal.Estimates.Uniform

/-! Uniform rejection from finite comparison data. The two unconditioned
estimates use the joint law, including the first cost at the chosen depth.
The multiplier C may include the reciprocal of the fixed outer prefix mass. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open Dyad

def restrictedCost (a : Dyad M) (C : N M) (q : Selector M) :=
  plus (stretch (times a.num C) q.k) 1

def freeCost (b : Dyad M) (C : N M) := plus (times b.num C) 1

def cutoff (b : Dyad M) (C : N M) (m : Fn M) (k : N M) :=
  rejectLevel (freeCost b C) (S k) (fun i => freeCost b (m i))

variable {a b : Dyad M} {T Z : Real M → Real M} {C r : N M}
  {q : Selector M} {G : N M → Dyad M}

theorem marginal_steps (h : Marginal T a)
    (v : ∀ d, r ≤ d → Change T q d C (G (S d)) (G d)) :
    Steps r (restrictedCost a C q) G :=
  fun d l => (v d l).marginal h

theorem joint_steps (h : Joint T Z b) (z : q.Matches Z)
    (v : ∀ d, Change T q d C (G (S d)) (G d)) :
    Steps 0 (freeCost b C) G :=
  fun d _ => (v d).joint h z

def Family (M : Model.{u}) :=
  N M → Real M → Selector M → N M → Dyad M

structure FiniteData (T : Real M → Real M) (r C : N M) (m : Fn M)
    (F U : Family M) : Prop where
  valid : ∀ n, 1 ≤ n → ∀ x q, InternalSeq (F n x q) ∧ InternalSeq (U n x q)
  step : ∀ n, 1 ≤ n → ∀ x q d, r ≤ d →
    Change T q d C (F n x q (S d)) (F n x q d)
  discard : ∀ n, 1 ≤ n → ∀ x q d, Restrict q (F n x q d) (U n x q d)
  free : ∀ n, 1 ≤ n → ∀ x q d, Change T q d C (U n x q (S d)) (U n x q d)
  initial : ∀ n, 1 ≤ n → ∀ x q d, Initial T q n (m d) (U n x q d)

/-- One internal n₀ for all larger n, all x, all matching tables
and every internal choice of their input and output lengths. -/
theorem separate_uniform {m : Fn M} {F U : Family M}
    (hm : Marginal T a) (hj : Joint T Z b) (h : FiniteData T r C m F U) (k : N M) :
    ∀ n, cutoff b C m k ≤ n → ∀ x q, q.Matches Z →
      Under r (restrictedCost a C q) (F n x q) (unit k) := by
  apply reject_all Z r (freeCost b C) (restrictedCost a C) (fun i => freeCost b (m i)) F U
  · exact fun n p x q => ⟨(h.valid n p x q).1,marginal_steps hm (h.step n p x q)⟩
  · exact fun n p x q d => (h.discard n p x q d).le
  exact fun n p x q z => ⟨(h.valid n p x q).2,joint_steps hj z (h.free n p x q),
    fun d => (h.initial n p x q d).joint hj z⟩

end FirstJump.Internal.Estimates
