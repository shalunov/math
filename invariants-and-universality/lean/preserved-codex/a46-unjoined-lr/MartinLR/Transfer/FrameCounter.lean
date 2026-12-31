import MartinLR.Transfer.StackGuard

/-! Pending frame identifiers are strictly below the next fresh
one. After a child j of group q has begun no smaller sibling can
reappear on the stack. -/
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

def Future (q i : N M) := q≤lo i
def Gone (q j i : N M) := lo i=q ∧ hi i<j

theorem futureD : LocalPred M (fun z => Safe (Future (counter z)) z) := by
  intro Γ A I z
  let r := Num.cond (z.lo.eq (Num.const 0)) z.hi.lo.lo z.hi.hi.lo.lo
  let a := backD (stackD z).up (Num.norm (IU823FO.V.last A))
  exact (IU823FO.D.allN ((a.lo.eq (Num.const _)).imp (r.up.le a.hi.lo.hi.lo).neg)).and
    ((z.lo.eq (Num.const _)).neg.imp ((z.lo.eq (Num.const _)).neg.imp
      (r.le z.hi.lo.hi.lo).neg))

theorem future_step (C : Course M) (s : Safe (Future (counter z)) z) :
    Safe (Future (counter (C.O.step z))) (C.O.step z) := by
  have h : counter z≤counter (C.O.step z) := bound C (Ops.one C.run rfl)
  apply progress C s
  · exact fun _ d e => d (ll h e)
  · intro i d e
    rw [Future,lo_cp] at e
    exact d (ll h e)
  intro e
  rw [Future,lo_cp,change,ite_eq_left e]
  exact fun r => ir _ (Sle.mp r)

theorem future (p : AtCall J k c x t) : Processed (Future (lo x)) t := by
  obtain ⟨n,r⟩ := p.1
  have h : ∀ n, Safe (Future (counter (C.O.run (atRoot J k) n))) (C.O.run (atRoot J k) n) := by
    apply IU823FO.D.ind (r:=fun i => Safe (Future (counter (C.O.run (atRoot J k) i)))
      (C.O.run (atRoot J k) i))
    · exact futureD (Ops.runD (active C) (Num.const _) (Num.norm (V.root M)))
    · rw [Ops.start (active C)]
      exact visit_safe.mpr (base_processed _)
    intro i d
    rw [Ops.more (active C)]
    exact future_step _ d
  have y := h n
  rw [r,visit_count] at y
  exact visit_safe.mp y

theorem goneD (q j : N M) : LocalPred M (Gone q j) :=
  fun i => (i.lo.eq (Num.const _)).and (i.hi.lt (Num.const _))

theorem safe_later (C : Course M) (d : q<counter x) (p : Safe (Gone q j) x)
    (v : C.O.Reaches x z) : Safe (Gone q j) z := by
  obtain ⟨n,rfl⟩ := v
  apply IU823FO.D.ind (r:=fun i => Safe (Gone q j) (C.O.run x i)) _ _ _ n
  · exact safeD (goneD q j) (Ops.runD (active C) (Num.const _) (Num.norm (V.root M)))
  · rwa [Ops.start (active C)]
  intro i a
  rw [Ops.more (active C)]
  apply progress C a (fun _ => id)
  · intro r h e
    rw [Gone,lo_cp,hi_cp] at e
    exact h ⟨e.1,IU823FO.trans (IU823FO.next _) e.2⟩
  intro _ h
  have w := tll d (bound C (show C.O.Reaches x (C.O.run x i) from ⟨_,rfl⟩))
  exact ne_of_lt w (h.1.symm.trans (lo_cp _ _))

theorem reaches_later (C : Course M) (a : C.O.Reaches z x) (b : C.O.Reaches z u)
    (r : counter x<counter u) : C.O.Reaches x u := by
  obtain ⟨i,rfl⟩ := a
  obtain ⟨j,rfl⟩ := b
  obtain ⟨d,rfl⟩ := apart ((total i j).resolve_right (fun v => nlt (increase C z (le_of_lt v)) r))
  exact ⟨d,(Ops.follow (active C) z i d).symm⟩

theorem gone (a : AtCall J k c x t) (b : AtCall J k u z p)
    (d : q<lo x) (r : lo x<lo z) (h : Processed (Gone q i) t) : Processed (Gone q i) p := by
  have y := reaches_later C a.1 b.1 (by rw [visit_count,visit_count];exact r)
  exact visit_safe.mp (safe_later C (by rw [visit_count];exact d) (visit_safe.mpr h) y)

theorem initial (C : Course M) (c y : N M) (b : Processed (Future q) t) :
    Processed (Gone q i) (stackAt C c q i y t) := by
  apply (child_processed _ _ _).mpr
  constructor
  · intro h
    rw [Gone,hi_cp] at h
    exact ir _ h.2
  intro j h w
  exact b j h (.inl w.1.symm)

end Guard
end Visits
end MartinLR.Transfer
