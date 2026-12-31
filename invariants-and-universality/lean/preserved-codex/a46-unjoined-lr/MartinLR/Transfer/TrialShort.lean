import MartinLR.Transfer.AwardData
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

def Short (k c x t l z s p σ m : N M) (T : Real M) :=
  ∃ r, r<Chunks.rows c (lo x) ∧
    tally (fun i => mark J O k c x t l z s p σ m r i T)
      (Schedule.lanes (plan c (lo x)).s) < Prediction.quota (plan c (lo x)).s

def extentAt (k c q p m : N M) :=
  cp (span J O.width k) (span J O.width k+m) + cp 0 (digitAt c q p (Schedule.lanes (plan c q).s))

theorem wide (u : span J O.width k≤p) (c q m : N M) :
    Ample J O k c q p (Schedule.lanes (plan c q).s) m (extentAt J O k c q p m) :=
  ⟨u,leP _ _,leQ _ _⟩

variable (obs : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))
include obs key

theorem shortD (k c x t l z s p σ m : N M) : Region M (Short J O k c x t l z s p σ m) := by
  intro Γ A X u
  let r := Num.norm (V.last A)
  exact IU823FO.D.exN ((r.lt (Num.const _)).and
    ((tallyD (P:=fun (y : Γ × M.obj) i => mark J O k c x t l z s p σ m (asN M y.2) i (X y.1))
      (markD J O obs key k c x t l z s p (Num.const σ) (Num.const m) r.up
        (Num.norm (V.last _)) u.up.up) (Num.const _)).lt (Num.const _)))

theorem shortL (k c x t l z s p σ m : N M) :
    Local (extentAt J O k c (lo x) p m) (Short J O k c x t l z s p σ m) := by
  rintro T U e ⟨r,b,u⟩
  have d (T) : LocalPred M (fun i => mark J O k c x t l z s p σ m r i T) :=
    fun i => markD J O obs key k c x t l z s p (Num.const σ) (Num.const m)
      (Num.const _) i (RV.const T)
  refine ⟨r,b,llt (tally_mono (d U) (d T) ?_) u⟩
  intro i l a
  exact (award_local J O (branchIn J k c x t) (ll (cpL _ _) (leP _ _)) (leP _ _)
    (ample_ranks (leQ _ _) l) e _ _ _ _ _).mpr a

theorem short_mono (h : m≤n) (k c x t l z s p σ : N M) (T : Real M) :
    Short J O k c x t l z s p σ m T → Short J O k c x t l z s p σ n T := by
  rintro ⟨r,b,u⟩
  have d (m : N M) : LocalPred M (fun i => mark J O k c x t l z s p σ m r i T) :=
    fun i => markD J O obs key k c x t l z s p (Num.const σ) (Num.const m)
      (Num.const _) i (RV.const T)
  exact ⟨r,b,llt (tally_mono (d n) (d m)
    (fun _ _ a => award_le J O (branchIn J k c x t) h a)) u⟩

theorem credits (r' : r<Chunks.rows c (lo x))
    (success : ∀ m, ¬Short J O k c x t l z s p σ m T) :
    Prediction.quota (plan c (lo x)).s ≤ tally
      (fun i => Credit J O (branch J k c x t) k c (lo x) l z s p r i (signs σ i) T)
      (Schedule.lanes (plan c (lo x)).s) := by
  apply Trial.finite_count (T:=fun m i => mark J O k c x t l z s p σ m r i T)
    _ (creditD J O obs key k c x t l z s p σ r T)
  · exact fun i _ _ _ a u => award_le J O (branchIn J k c x t) a u
  · exact fun i _ => award_iff J O (branchIn J k c x t) _ _ _ _ _ _ _ _ _ _ _
  · exact fun m => (total _ _).resolve_right (fun p => success m ⟨r,r',p⟩)
  exact fun m i => markD J O obs key _ _ _ _ _ _ _ _ (Num.const _) m
    (Num.const _) i (RV.const T)

end Book
end Visits
end MartinLR.Transfer
