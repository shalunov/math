import MartinLR.Transfer.EarlierExposure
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

def traceAt (a : Fn M) (k c q l z s p i m : N M) (G : Coins y₀) :=
  Register.history C.K (slice J a k c q l z s i) (span J O.width k) (span J O.width k + m)
    (digitAt c q p i) (widthAt c q) G

def readingAt (a : Fn M) (k c q l z s p i m : N M) (G : Coins y₀) :=
  Register.reread C.K (slice J a k c q l z s i) (span J O.width k) (span J O.width k + m)
    (digitAt c q p i) (widthAt c q) G

def sourceAt (p : N M) (G : Coins y₀) (X : Real M) (i : N M) :=
  fill (hold p) X (Energy.point G i)

def event (a : Fn M) (k c q l z s p r i m : N M) (sign : Prop)
    (G : Coins y₀) (X : Real M) (y : N M) :=
  Award J O a k c q l z s p r i m sign (sourceAt p G X y)

theorem rank_size (c q : N M) : pow (widthAt c q)=Chunks.rows c q := by
  simp only [widthAt,Allocation.rankBits,Chunks.rows,Rates.ranks,←Counting.mul_eq,Limit.mul_bridge]
  rfl

theorem trial_size (c q : N M) :
    Schedule.lanes (plan c q).s=Rates.countTrials (plan c q).s := by
  simp only [Schedule.lanes,Rates.countTrials,←Counting.mul_eq,Limit.mul_bridge]
  rfl

theorem traceIn (a : Fn M) (k c q l z s p i m : N M) (G : Coins y₀) :
    Inside (traceAt J O a k c q l z s p i m G) :=
  Register.historyIn C.K (sliceD J _ _ _ _ _ _ _ _) _ _ _ _ G

theorem trace_off (a : Fn M) (k c q l z s p i m : N M) (G : Coins y₀) (y : N M) :
    omitted J O a k c q l z s p i m (Energy.point G y)
      (Energy.point G (traceAt J O a k c q l z s p i m G y)) G.width :=
  Register.changed C.K (sliceD J _ _ _ _ _ _ _ _) _ _ _ _ G 0 y

theorem split_read (a : Fn M) (k c q l z s p i m : N M) (G : Coins y₀) (y : N M)
    (P : N M → Prop) (w : N M) :
    let L := span J O.width k
    let h := sizeAt J O a k c q l z s i
    let R := Mesh.count (L+m) h
    let T := Energy.point G y
    (sampleRank c q p i T=w ∧ P (refineAt J O a k c q l z s i m T)) ↔
      ∃ r, r<R ∧ readingAt J O a k c q l z s p i m G y=w*R+r ∧ P r := by
  intro L h R T
  have r : refineAt J O a k c q l z s i m T<R := Mesh.size _ _ _
  change _ ↔ ∃ j, j<R ∧ sampleRank c q p i T*R+refineAt J O a k c q l z s i m T=w*R+j ∧ P j
  constructor
  · exact fun f => ⟨_,r,by rw [f.1],f.2⟩
  rintro ⟨j,l,t,u⟩
  have d := uniqueIndex r l t
  rw [d] at t
  exact ⟨d,(cancel t).symm ▸ u⟩

variable {G : Coins y₀}

include eq in
theorem trace_iff (d : Usable J k c (lo x) l z) (w : Branches J k c x t a) (a' : Inside a)
    (lim : Cut.Limit C.K (cutOf c)) (b : Spaced s n (Chunks.offset c (lo x))) (g : i<n)
    (u : Ample J (J.observer B v v' y') k c (lo x) p n m G.width)
    (X₀ : Real M) (r y : N M) (sign : Prop) :
    let O := J.observer B v v' y'
    let q := lo x
    let U := sourceAt p G X₀ (traceAt J O a k c q l z s p i m G y)
    let f := track J O k c q l z s r U i
    let R := readingAt J O a k c q l z s p i m G y
    event J O a k c q l z s p r i m sign G X₀ y ↔
      ¬Eligible J O k c q l z s r i U ∨
      Mesh.Trial.matched (sizeAt J O a k c q l z s i) (span J O.width k)
        (Rates.invDelta (plan c q).s) (function J O a k c q l z s i f U)
        (choice J O a k c q l z s i f U) sign m (minim (Matching J O k c q l z s r i U)) R := by
  intro O q U f R
  have h := trace_off J O a k c q l z s p i m G y
  have l := remember J O u.late (ll (cpL _ _) u.array) h X₀
  have j := saved_info J v v' y' eq d w a' lim b g l
  unfold event sourceAt
  rw [known_award J O j,rank_from,refine_from J O d w lim b g]
  exact or_congr Iff.rfl (split_read J O a _ _ _ _ _ _ _ _ _ G y _ _)

end Book
end Visits
end MartinLR.Transfer
