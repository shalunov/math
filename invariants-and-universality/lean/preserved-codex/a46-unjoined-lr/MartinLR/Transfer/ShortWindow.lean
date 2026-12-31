import MartinLR.Transfer.ShortOracle
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 310000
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
variable {a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {K' L' R'' F' G' W' P' H' T'' S' U'' : Fn M}
variable (y : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))

variable {T''' W'' : Fn M}

def useDraw (k c q m j : N M) := extentAt J O k c q (rankStart J O q j) m

def useAll (k c q m : N M) :=
  Allocation.extent J O q + sigma (blocks J q) (useDraw J O k c q m)

include y

theorem useDrawPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (m : Computes C.o W') (j : Computes C.o f) :
    Computes C.o (fun r => useDraw J O (K' r) (a r) (b r) (W' r) (f r)) :=
  let n := spanPC J k (wPC O y)
  let d := mulPC (kon 2) (Allocation.scalePC c q)
  (n.pair (n.add m)).add ((kon 0).pair ((rankStartPC J O y q j).add (mulPC (countPC c q) d)))

theorem useAllPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (m : Computes C.o W') :
    Computes C.o (fun r => useAll J O (K' r) (a r) (b r) (W' r)) :=
  ((Allocation.extentPC J O y).ap q).add
    (MartinLR.Weighted.sigmaPC (F:=fun r => useDraw J O (K' r) (a r) (b r) (W' r)) ((blocksPC J).ap q)
      (useDrawPC J O y (k.ap ident.left) (c.ap ident.left) (q.ap ident.left) (m.ap ident.left) ident.right))

variable {σ : N M}

include key

theorem badDrawL (g : j<blocks J (lo x)) (k c t σ m : N M) :
    Local (useAll J O k c (lo x) m) (BadDraw J O k c x t σ m j) := by
  rintro T U e ⟨l,z,a,d⟩
  have b : Agree (lane 0 T) (lane 0 U) (beginAt J O (lo x)+Allocation.reserve J (lo x)) :=
    lane_agree 0 (leP _ _) e
  have w : roll J O T (lo x)=roll J O U (lo x) :=
    Allocation.read_roll J O (b.mono (monoR _ (leP _ _)))
  have r : Allocation.phase J O T (lo x) j=Allocation.phase J O U (lo x) j :=
    Allocation.pair_local (b.mono (ll (monoR _ (leP _ _)) (Allocation.finished J O g)))
  have u : Inside (useDraw J O k c (lo x) m) :=
    (useDrawPC J O y (kon _) (kon _) (kon _) (kon _) ident).1
  rw [r] at d
  unfold Allocation.At at a
  rw [w] at a
  exact ⟨l,z,a,shortL J O y key k c x t l z _ _ _ m T U
    (e.mono (ll (MartinLR.Weighted.summand (a:=useDraw J O k c (lo x) m) u g) (leQ _ _))) d⟩

theorem failedL (k c x t σ m : N M) :
    Local (useAll J O k c (lo x) m) (Failed J O k c x t σ m) := by
  rintro T U e ⟨j,g,w⟩
  exact ⟨j,g,badDrawL J O y key g _ _ _ _ _ _ _ e w⟩

theorem failedMono (k c x t σ : N M) (u : m≤n) (T : Real M) :
    Failed J O k c x t σ m T → Failed J O k c x t σ n T := by
  rintro ⟨j,g,l,z,w,v⟩
  exact ⟨j,g,l,z,w,short_mono J O y key u _ _ _ _ _ _ _ _ _ T v⟩

theorem failedD (k c x t σ : N M) : ChoiceDef M (Failed J O k c x t σ) :=
  Test.internal_event (useAllPC J O y (kon _) (kon _) (kon _) ident) (failedL J O y key k c x t σ)
    (failedPC J O y key (kon _) (kon _) (kon _) (kon _) (kon _) ident.left ident.right)

theorem checkedDraw (k c x t σ m : N M) :
    ChoiceDef M (fun j T => j<blocks J (lo x) ∧ BadDraw J O k c x t σ m j T) := by
  apply Test.internal_event (kon (useAll J O k c (lo x) m) (o:=C.o))
  · rintro j T U h ⟨b,a⟩
    exact ⟨b,badDrawL J O y key b _ _ _ _ _ _ _ h a⟩
  exact (Check.lt ident.left (kon _)).both
    (badDrawPC J O y key (kon _) (kon _) (kon _) (kon _) (kon _) (kon _) ident.left ident.right)

end Book
end Visits
end MartinLR.Transfer
