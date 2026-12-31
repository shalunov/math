import MartinLR.Transfer.ActualLists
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

namespace Allocation
variable {p s b₀ : N M} {I U' V' L' : Γ → N M} {R' : Γ → Real M}

def pair (p s : N M) (T : Real M) :=
  cp (S (Cubical.rank (Binary.tail T p) (scaleBits s)))
    (Schedule.span s + Cubical.rank (Binary.tail T (p+scaleBits s)) (offsetBits s))

theorem pairD (p : Num A I) (s : Num A U') (r : RV A R') :
    Num A (fun z => pair (I z) (U' z) (R' z)) := by
  let a := timesD (Num.const 36) s
  let b := ((timesD (Num.const 24) s).add (powD a).s).s
  have c : Num A (fun z => Schedule.span (U' z)) := by
    simp only [span_pow]
    exact powD b
  exact (rankD (Binary.tailD r p) a).s.cp
    (c.add (rankD (Binary.tailD r (p.add a)) b))

theorem pair_bound (p s : N M) (T : Real M) :
    0<lo (pair p s T) ∧ lo (pair p s T) ≤ Schedule.steps s ∧
    Schedule.span s≤hi (pair p s T) ∧ hi (pair p s T)<2*Schedule.span s := by
  simp only [pair,lo_cp,hi_cp]
  refine ⟨ltS.mpr (zle _),Sle.mpr (rank_bound _ _),leP _ _,?_⟩
  rw [show 2*Schedule.span s=Schedule.span s+Schedule.span s by grind,span_pow]
  exact strictR _ (rank_bound _ _)

theorem spaced (p s : N M) (T : Real M) :
    Spacing.Spaced (pair p s T) (Schedule.lanes s) (Schedule.span s) := by
  obtain ⟨a,b,c,d⟩ := pair_bound p s T
  apply Spacing.parameters a b _ (pow_pos _) c
  · simp only [←Counting.mul_eq,Limit.mul_bridge]
    exact d
  simp only [←Counting.mul_eq,Limit.mul_bridge]
  rfl

theorem pair_local (h : Agree T T' (p+pairBits s)) :
    pair p s T=pair p s T' := by
  unfold pair
  have u : Agree (Binary.tail T p) (Binary.tail T' p) (scaleBits s) := by
    intro j l
    rw [Binary.tail_bit,Binary.tail_bit]
    exact h _ (strictR _ (tll l (leP _ _)))
  have v : Agree (Binary.tail T (p+scaleBits s)) (Binary.tail T' (p+scaleBits s)) (offsetBits s) := by
    intro j l
    rw [Binary.tail_bit,Binary.tail_bit,show p+scaleBits s+j=p+(scaleBits s+j) by grind]
    exact h _ (strictR _ (strictR _ l))
  rw [rank_agree u,rank_agree v]

theorem extend (h : Agree T T' p) (a : Agree (Binary.tail T p) (Binary.tail T' p) n) :
    Agree T T' (p+n) := by
  intro j l
  rcases total p j with e|e
  · obtain ⟨i,b⟩ := apart e
    rw [b] at l ⊢
    have u : i<n := (total _ _).resolve_left (fun v => nlt (monoR _ v) l)
    have t := a i u
    rwa [Binary.tail_bit,Binary.tail_bit] at t
  exact h _ e

theorem recover (b : Cubical.rank T p = Cubical.rank T' p)
    (a : pair p s T = pair p s T') : Agree T T' (p+pairBits s) := by
  obtain ⟨h,r⟩ := cp_inj a
  have e := extend (Binary.agree_rank b) (Binary.agree_rank (injS h))
  have v := anti (drop_add (.inl r)) (drop_add (.inl r.symm))
  rw [pairBits,show p+(scaleBits s+offsetBits s)=(p+scaleBits s)+offsetBits s by grind]
  exact extend e (Binary.agree_rank v)

end Allocation
end Visits
end MartinLR.Transfer
