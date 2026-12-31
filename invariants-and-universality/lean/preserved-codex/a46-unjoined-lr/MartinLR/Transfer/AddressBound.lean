import MartinLR.Transfer.SlotCount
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
open Register Register.Sequence
variable {m' n' q' : N M}
open CDF.Kernel
variable (key : Computes C.o (IU823FO.bit C.K))
variable {S' U'' : Fn M}

def chargeList (d : N M) := sigma (lo d) (IU823FO.look d)

def chargeAfter (k i : N M) :=
  chargeList (Walk.support ((J.board k).afterState i))

def ceiling (k : N M) := S (sigma (J.last k) (chargeAfter J k))

theorem chargePC (d : Computes o a) : Computes o (fun i => chargeList (a i)) :=
  MartinLR.Weighted.sigmaPC (F:=fun z => IU823FO.look (a z)) d.left
    ((d.ap ident.left).look ident.right)

theorem afterPC (k : Computes C.o a) (i : Computes C.o b) :
    Computes C.o (fun r => chargeAfter J (a r) (b r)) :=
  let w := J.rowPC k i
  chargePC (C.run.leaf.ap (w.right.left.pair w.right.right.left)).right.right.left

theorem ceilingPC : Computes C.o (ceiling J) :=
  (MartinLR.Weighted.sigmaPC (F:=chargeAfter J) J.lastPC (afterPC J ident.left ident.right)).succ

theorem used_bound (d : Used J k c q p r) : r<ceiling J k := by
  obtain ⟨i,l,_,j,v,rfl⟩ := d
  exact ltS.mpr (ll (Bill.member (Lottery.look_in _) v)
    (Bill.member (afterPC J (kon k) ident).1 l))

def mask (m : N M) (P : N M → Prop) :=
  cp m (tab m (fun i => if P i then 1 else 0))

def decode (w i : N M) := i<lo w ∧ look (hi w) i=1

variable {P : N M → Prop} {P' : N M → N M → Prop}

theorem maskPC (m : Computes o a) (p : Property o P') :
    Computes o (fun r => mask (a r) (P' r)) :=
  m.pair (Computes.tab (r:=fun z i => if P' z i then 1 else 0) m
    (Check.choose p (kon 1) (kon 0)))

theorem decodePC (p : Computes o a) :
    Property o (fun r => decode (a r)) :=
  (Check.lt ident.right (p.left.ap ident.left)).both
    (Check.eq ((p.right.ap ident.left).look ident.right) (kon 1))

theorem decode_eq (d : LocalPred M P) (b : ∀ i, P i → i<m) :
    decode (mask m P)=P := by
  have e : Inside (fun i => if P i then 1 else 0) :=
    graph_exists (Num.cond (d (Num.norm (V.root M))) (Num.const _) (Num.const _))
  funext i
  simp only [decode,mask,lo_cp,hi_cp]
  apply propext
  constructor
  · rintro ⟨v,h⟩
    rw [look_tab e v] at h
    split at h
    next p => exact p
    exact (ne_of_lt (show (0:N M)<1 from IU823FO.next 0) h).elim
  intro h
  exact ⟨b i h,by rw [look_tab e (b i h),ite_eq_left h]⟩

end Slots
end Book
end Visits
end MartinLR.Transfer
