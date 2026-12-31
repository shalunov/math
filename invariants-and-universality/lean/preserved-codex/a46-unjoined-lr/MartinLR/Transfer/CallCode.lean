import MartinLR.Transfer.FreshSchedule

/-! Decision of the actionable limit visits using the scheduler's
actual oracle. Infinite initial segment at a limit needs no oracle. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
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

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}

def root (i : N M) := lo (point J i)
def args (i : N M) := dataAt (config J i)
def stack (i : N M) := trail (config J i)
def LimitCall (i : N M) :=
  AtCall J (root J i) (nodeID J i) (args J i) (stack J i) ∧ Cut.Limit C.K (cutOf (nodeID J i))

theorem real_call (h : AtCall J k c x t) :
    root J (lo x)=k ∧ nodeID J (lo x)=c ∧ args J (lo x)=x ∧ stack J (lo x)=t := by
  obtain ⟨i,b⟩ := h.1
  have v : entry J k i=visit c x t := b
  have g := asVisit J v
  simp only [root,nodeID,args,stack,selected_at J g,config_at J g,v,dataAt,visit,trail,lo_cp,hi_cp,
    and_self]

theorem from_args (h : 0<i) :
    lo (args J i)=i ∧ C.O.Reaches (atRoot J (root J i))
      (visit (nodeID J i) (args J i) (stack J i)) := by
  have a : lo (config J i)=1 := (selected J h).1
  have b : counter (config J i)=i := (selected J h).2
  rw [counter,ite_eq_right (fun e => nz (a.symm.trans e))] at b
  refine ⟨b,hi (point J i),?_⟩
  change config J i=_
  simp only [visit,args,stack,nodeID,trail,dataAt,full_pair,←a]

theorem unbounded (w : Full K) (h : Cut.Limit K β) : Infinite K β := by
  intro n
  obtain ⟨j,p,y⟩ := Cut.upper w h (ident (o:=IU823FO.bit K)).1 (S n)
  obtain ⟨i,b,u⟩ := h.2 j p
  exact ⟨i,(total i n).resolve_left (fun e => y i (ltS.mpr e) b u),b⟩

theorem test_limit (C : Course M) (c x : N M) :
    (C.δ (Walk.key c x)≠0 ∧ lo (pred (C.δ (Walk.key c x)))≠0) ↔ Cut.Limit C.K (cutOf c) := by
  refine ⟨fun h => ?_,fun e => dispatch_limit e x⟩
  rcases C.impl.dispatch.get c x with g|⟨_,_,q⟩|⟨l,_⟩
  · exact (h.1 g.2).elim
  · exact (h.2 (by rw [q,pred_s,lo_cp])).elim
  exact l

def Eligible (i : N M) := 0<i ∧ LimitCall J i

theorem eligiblePC (r : Computes C.o f) :
    Check C.o (fun z => Eligible J (f z)) := by
  let k := (pointPC J).left.ap r
  let c := (nodePC J).ap r
  let x := ((configPC J).ap r).right.right.left
  let t := ((configPC J).ap r).right.right.right
  let y := J.statesPC.ap k
  let u := (recentPC y).right.right.left
  let e := C.active.power.ap k
  let m := (mulPC (kon 3) (powerPC' e y)).succ
  let l := C.run.disp.ap (keyPC c x)
  let a := c.right.right.left
  have q : Accessible C.o (fun _ => C.Z) := J.rankPC.ap ident.right
  have d : Check C.o (fun z => ∃ j, j<S (J.last (root J (f z))) ∧
      ReadyAt J (root J (f z)) (nodeID J (f z)) (args J (f z)) (stack J (f z)) j) :=
    checkSome (readyAll J (k.ap ident.left) (c.ap ident.left) (x.ap ident.left) (t.ap ident.left)
      ident.right) (J.lastPC.ap k).succ
  have v := ((Check.eq l (kon 0)).neg.both (Check.eq l.prev.left (kon 0)).neg).both
    ((Check.eq c.right.right.right.right m).both
      ((Test.orPC (Check.le (u.add e) a) ((Check.le u a).both (Check.le e c.right.left))).both
        ((Check.le c.right.right.right.left (PathClass.rank_access q a)).both d)))
  apply ((Check.lt (kon 0) r).both v).congr
  intro i
  let k := root J (f i)
  let c := nodeID J (f i)
  let x := args J (f i)
  let t := stack J (f i)
  constructor
  · rintro ⟨h,l,y,p,b,j,_,g⟩
    have w := (test_limit C c x).mp l
    exact ⟨h,⟨(from_args J h).2,⟨y,p.imp_right (fun r => ⟨r.1,r.2,unbounded C.order w⟩)⟩,
      b,(prior_iff J k c x t).mpr ⟨j,g⟩⟩,w⟩
  rintro ⟨h,⟨_,⟨y,p⟩,b,z⟩,l⟩
  obtain ⟨j,g⟩ := (prior_iff J k c x t).mp z
  exact ⟨h,(test_limit _ _ _).mpr l,y,p.imp_right (fun r => ⟨r.1,r.2.1⟩),b,j,ltS.mpr g.1,g⟩

end Slots
end Book
end Visits
end MartinLR.Transfer
