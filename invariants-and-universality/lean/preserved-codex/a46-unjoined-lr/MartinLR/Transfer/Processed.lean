import MartinLR.Transfer.ActualChild
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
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

variable {P : N M → Prop}
def popOne (x : N M) := if lo x=1 then hi (hi (hi x)) else 0
def back (t n : N M) := iter t (fun _ => popOne) n

def Processed (P : N M → Prop) (t : N M) :=
  ∀ n, lo (back t n)=1 → ¬P (hi (lo (hi (back t n))))

theorem popD {I : Γ → N M} (x : Num A I) : Num A (fun a => popOne (I a)) :=
  Num.cond (x.lo.eq (Num.const _)) x.hi.hi.hi (Num.const _)

theorem popStep : Step (fun _ => @popOne M) := fun _ x => popD x

theorem backD {I V : Γ → N M} (x : Num A I) (n : Num A V) :
    Num A (fun z => back (I z) (V z)) :=
  Num.iter (s:=fun _ _ => popOne) x n (popD (Num.norm (IU823FO.V.last A.up)))

theorem processedD (d : LocalPred M P) : LocalPred M (Processed P) := by
  intro Γ A V t
  have a := backD t.up (Num.norm (IU823FO.V.last A))
  exact IU823FO.D.allN ((a.lo.eq (Num.const _)).imp (d a.hi.lo.hi).neg)

theorem base_processed (P : N M → Prop) : Processed P 0 := by
  intro n h
  have a : back (0:N M) n=0 := by
    apply IU823FO.D.ind (r:=fun n => back (0:N M) n=0)
      ((backD (Num.const _) (Num.norm (V.root M))).eq (Num.const _)) (iter_zero _ popStep) _ n
    intro i v
    rw [back,iter_succ _ popStep,show iter 0 (fun _ => popOne) i=0 from v,popOne,lo_zero,
      ite_eq_right (Ne.symm nz)]
  rw [a,lo_zero] at h
  exact (nz h.symm).elim

theorem tail_back (t n : N M) : back t (S n)=back (popOne t) n := by
  apply IU823FO.D.ind (r:=fun n => back t (S n)=back (popOne t) n) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (backD (Num.const t) i.s).eq (backD (Num.const _) i)
  · rw [back,back,iter_succ _ popStep,iter_zero _ popStep,iter_zero _ popStep]
  intro i v
  unfold back at v ⊢
  rw [iter_succ _ popStep,iter_succ (popOne t) popStep,v]

theorem back_zero (t : N M) : back t 0=t := iter_zero _ popStep

theorem child_processed (C : Course M) (c y : N M) :
    Processed P (stackAt C c i j y t) ↔ ¬P (cp i j) ∧ Processed P t := by
  have e : popOne (stackAt C c i j y t)=t := by
    simp only [stackAt,popOne,Walk.push,lo_cp,hi_cp,ite_true]
  constructor
  · intro p
    refine ⟨?_,fun n => ?_⟩
    · have h := p 0
      simp only [back_zero,stackAt,Walk.push,frame,lo_cp,hi_cp] at h
      exact h trivial
    have h := p (S n)
    rwa [tail_back,e] at h
  rintro ⟨a,b⟩ n
  rcases casesN n with rfl|⟨n,rfl⟩
  · simp only [back_zero,stackAt,Walk.push,frame,lo_cp,hi_cp]
    exact fun _ => a
  rw [tail_back,e]
  exact b n

end Visits
end MartinLR.Transfer
