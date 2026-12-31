import MartinLR.Transfer.AwardOracle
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

open CDF.Kernel

variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}
open CDF.Kernel.Mesh

def window (k c q p i m : N M) :=
  cp (span J O.width k) (span J O.width k+m) + cp 0 (digitAt c q p i+widthAt c q)

def signs (σ i : N M) := look σ i=1

def mark (k c x t l z s p σ m r i : N M) :=
  Award J O (branch J k c x t) k c (lo x) l z s p r i m (signs σ i)

theorem mark_local (k c x t l z s p σ m r i : N M) :
    Local (window J O k c (lo x) p i m) (mark J O k c x t l z s p σ m r i) :=
  fun _ _ e => (award_local J O (branchIn J k c x t) (ll (cpL _ _) (leP _ _))
    (leP _ _) (leQ _ _) e l z s r (signs σ i)).mp

theorem windowD (k c q p : N M) (i : Num A I) (m : Num A H) :
    Num A (fun z => window J O k c q p (I z) (H z)) :=
  let n := Num.const (A:=A) (span J O.width k)
  let d := Num.const (A:=A) (widthAt c q)
  (n.cp (n.add m)).add ((Num.const 0).cp (((Num.const p).add (timesD i d)).add d))

variable (obs : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))

include obs key

theorem markD (k c x t l z s p : N M) (σ : Num A Sig) (m : Num A H) (r : Num A U')
    (i : Num A I) (u : RV A R') :
    IU823FO.D A (fun y => mark J O k c x t l z s p (Sig y) (H y) (U' y) (I y) (R' y)) := by
  let a := ident (o:=C.o)
  let b := a.right.right.right
  let h := awardPC J O obs key (kon k) (kon c) (kon x) (kon t) (kon l) (kon z)
    (kon s) b.left b.right (kon p) a.right.right.left a.right.left
    (Check.eq (a.left.look b.left) (kon 1))
  let f := cylD u (windowD J O k c (lo x) p i m)
  apply (h.localPred (σ.cp (m.cp (r.cp (i.cp f))))).congr
  intro j
  simp only [lo_cp,hi_cp]
  have y := agreeCyl (sample_mem (Cyl (R' j) (window J O k c (lo x) p (I j) (H j))))
  have v := mark_local J O k c x t l z s p (Sig j) (H j) (U' j) (I j)
  exact ⟨v _ _ (fun _ e => (y _ e).symm),v _ _ y⟩

theorem real_data (k c x t l z s p σ m : N M) (G : Coins y₀) (X₀ : Real M) :
    Trial.Data (fun _ r i y => mark J O k c x t l z s p σ m r i (sourceAt p G X₀ y)) :=
  fun _ r i y => markD J O obs key k c x t l z s p (Num.const _) (Num.const _) r i
    (fillD (holdD p) (RV.const _) (pointD G y))

theorem creditD (k c x t l z s p σ r : N M) (T : Real M) :
    LocalPred M (fun i => Credit J O (branch J k c x t) k c (lo x) l z s p r i (signs σ i) T) := by
  intro Γ A I i
  apply (IU823FO.D.allN (r:=fun y m =>
    mark J O k c x t l z s p σ m r (I y) T) ?_).congr
  · exact fun j => (award_iff J O (branchIn J k c x t) _ _ _ _ _ _ _ _ _ _ _).symm
  exact markD J O obs key k c x t l z s p (Num.const _) (Num.norm (V.last A))
    (Num.const _) i.up (RV.const _)

end Book
end Visits
end MartinLR.Transfer
