import MartinLR.Transfer.Landing
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1700000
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

namespace Book
variable {y a' b' i' j' : N M}

def data (v : N M) := if lo v=0 then lo (hi v) else dataAt v

def Kept (r x y : N M) := (saved r x → saved r y) ∧ (recorded r x → recorded r y)

theorem unchanged (r : N M) (p : hi x=hi y) : Kept r x y := by
  simp only [Kept,saved,recorded,ledger,support,p,imp_self,and_self]

theorem visited (c x t : N M) : data (visit c x t)=x := by
  simp only [data,dataAt,visit,lo_cp,hi_cp,nz,ite_false]
theorem finished (x t : N M) : data (done x t)=x := by
  simp only [data,done,lo_cp,hi_cp,ite_true]
theorem processed (c x t : N M) : data (process c x t)=x := by
  simp only [data,dataAt,process,lo_cp,hi_cp]
  exact ite_eq_right (sn _)

theorem keep_step (C : Course M) (z r : N M) : Kept r (data z) (data (C.O.step z)) := by
  unfold Ops.step
  dsimp only
  by_cases e : lo z=0
  · rw [ite_eq_left e,Ops.pop,show data z=lo (hi z) by rw [data,ite_eq_left e]]
    split
    · rw [processed]
      change Kept r _ (reserveOp C.K (resume _ _ _))
      rw [reserve_at]
      refine ⟨(Walk.progress _ _ _ _).2.1 _,?_⟩
      simp only [recorded,support,reserve,hi_cp,imp_self]
    rw [finished];exact unchanged _ rfl
  rw [ite_eq_right e,show data z=lo (hi (hi z)) by rw [data,ite_eq_right e]; rfl]
  split
  · unfold Ops.enter
    dsimp only
    split
    · rw [finished]
      change Kept r _ (leaf C.f C.g (cp _ _))
      rw [leaf_at]
      constructor
      · simp only [saved,ledger,storeLeaf,lo_cp,hi_cp,imp_self]
      intro h
      unfold recorded
      simp only [storeLeaf,support,lo_cp,hi_cp]
      exact (contains_concat _ _ _).mpr (.inl h)
    split
    · rw [visited]; exact unchanged _ (by rw [Walk.advance,hi_cp])
    rw [processed];exact unchanged _ (by rw [Walk.advance,hi_cp])
  unfold Ops.splitAt
  dsimp only
  split
  · rw [visited];exact unchanged _ rfl
  rw [finished];exact unchanged _ rfl

theorem dataPC (v : Computes o a) : Computes o (fun i => data (a i)) :=
  (Check.eq v.left (kon 0)).choose v.right.left v.right.right.left

theorem keep (C : Course M) (x r t : N M) : Kept r (data x) (data (C.O.run x t)) := by
  apply IU823FO.D.ind (r:=fun i => Kept r (data x) (data (C.O.run x i))) _ _ _ t
  · let u := (FnV.fixed (dataPC (Ops.runPC C.run (kon x) ident)).1).call (Num.norm (V.root M))
    exact ((containsD (Num.const _) (Num.const r)).imp
      (containsD u.hi.lo (Num.const r))).and
      ((containsD (Num.const _) (Num.const r)).imp (containsD u.hi.hi.lo (Num.const r)))
  · rw [Ops.start (active C)]; exact unchanged _ rfl
  intro i h
  rw [Ops.more (active C)]
  have l := keep_step C (C.O.run x i) r
  exact ⟨l.1 ∘ h.1,l.2 ∘ h.2⟩

theorem monotone (C : Course M) {z : N M}
    (p : C.O.Reaches z x) (q : C.O.Reaches z y) (h : counter x<counter y) (r : N M) :
    Kept r (data x) (data y) := by
  obtain ⟨i,rfl⟩ := p
  obtain ⟨j,rfl⟩ := q
  obtain ⟨d,rfl⟩ := apart ((total i j).resolve_right (fun g => nlt (increase C z (le_of_lt g)) h))
  change Kept r (data (C.O.run z i)) (data (C.O.run z (i+d)))
  rw [Ops.follow (active C)]
  exact keep _ _ _ _

end Book
end Visits
end MartinLR.Transfer

