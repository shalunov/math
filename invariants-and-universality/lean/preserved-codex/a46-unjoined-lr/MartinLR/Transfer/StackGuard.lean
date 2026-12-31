import MartinLR.Transfer.IssuedMove

/-! Stack safety through every machine instruction, including pop.
A processing frame not yet pushed counts as pending. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Guard
variable {P Q : N M → Prop} {h p : N M} {I H : Γ → N M}

def stack (z : N M) := if lo z=0 then hi (hi z) else trail z

def Safe (P : N M → Prop) (z : N M) :=
  Processed P (stack z) ∧ (lo z≠0 → lo z≠1 → ¬P (hi (nodeAt z)))

theorem stackD (z : Num A I) : Num A (fun a => stack (I a)) :=
  Num.cond (z.lo.eq (Num.const 0)) z.hi.hi z.hi.hi.hi

theorem safeD (p : LocalPred M P) : LocalPred M (Safe P) :=
  fun z => (processedD p (stackD z)).and ((z.lo.eq (Num.const _)).neg.imp
    ((z.lo.eq (Num.const _)).neg.imp (p z.hi.lo.hi).neg))

theorem visit_safe : Safe P (visit c x t) ↔ Processed P t := by
  simp only [Safe,stack,visit,trail,hi_cp,lo_cp,ite_eq_right (show (1:N M)≠0 from sn 0)]
  exact ⟨And.left,fun h => ⟨h,fun _ g => (g rfl).elim⟩⟩

theorem done_safe (x : N M) (p : Processed P t) : Safe P (done x t) := by
  simp only [Safe,stack,done,hi_cp,lo_cp,ite_true]
  exact ⟨p,fun g => (g rfl).elim⟩

theorem process_safe (c x : N M) (p : Processed P t) (d : ¬P (hi c)) :
    Safe P (process c x t) := by
  simp only [Safe,stack,trail,process,hi_cp,lo_cp,nodeAt,ite_eq_right (show (2:N M)≠0 from sn 1)]
  exact ⟨p,fun _ _ => d⟩

theorem pushed (c u : N M) (p : Processed P t) (d : ¬P (hi c)) :
    Processed P (Walk.push c u t) := by
  intro n
  rcases casesN n with rfl|⟨i,rfl⟩
  · simp only [back_zero,Walk.push,lo_cp,hi_cp]
    exact fun _ => d
  have e : popOne (Walk.push c u t)=t := by
    simp only [popOne,Walk.push,lo_cp,hi_cp,ite_true]
  rw [tail_back,e]
  exact p i

theorem progress (C : Course M) (p : Safe P z)
    (old : ∀ i, ¬P i → ¬Q i) (inc : ∀ i, ¬P i → ¬Q (cp (lo i) (S (hi i))))
    (new : lo z=1 → ¬Q (cp (counter z) 0)) : Safe Q (C.O.step z) := by
  have s : Processed Q (stack z) := fun n w => old _ (p.1 n w)
  unfold Ops.step
  dsimp only
  by_cases d : lo z=0
  · rw [ite_eq_left d,Ops.pop]
    have e := p.1
    rw [stack,ite_eq_left d] at s e
    split
    next h =>
      apply process_safe
      · intro n
        have f := s (S n)
        rw [tail_back,popOne,ite_eq_left h] at f
        exact f
      have f := e 0
      rw [back_zero] at f
      rw [onward,frame,hi_cp]
      exact inc _ (f h)
    exact done_safe _ s
  rw [stack,ite_eq_right d] at s
  rw [ite_eq_right d]
  split
  next e =>
    unfold Ops.enter
    dsimp only
    split
    · exact done_safe _ s
    split
    · exact visit_safe.mpr s
    apply process_safe _ _ s
    rw [frame,hi_cp]
    have f := new e
    rwa [counter,ite_eq_right d] at f
  next e =>
    unfold Ops.splitAt
    dsimp only
    split
    · exact visit_safe.mpr (pushed _ _ s (old _ (p.2 d e)))
    exact done_safe _ s

end Guard
end Visits
end MartinLR.Transfer
