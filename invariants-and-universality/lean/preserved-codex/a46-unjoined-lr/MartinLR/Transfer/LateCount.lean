import MartinLR.Transfer.OpenTrialTest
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

def Earned (T : Real M) (k c x t j l z σ r i : N M) :=
  Credit J O (branch J k c x t) k c (lo x) l z (Allocation.phase J O T (lo x) j)
    (rankStart J O (lo x) j) r i (signs σ i) T

def sampledWord (T : Real M) (k c q j l z i : N M) :=
  pick J O k c q l z (Allocation.phase J O T q j) i (sampleRank c q (rankStart J O q j) i T) T

def ActualWin (D T : Real M) (k c x t j l z σ i : N M) :=
  let s := Allocation.phase J O T (lo x) j
  Wins J O (branch J k c x t) k c (lo x) l z s i (sampledWord J O T k c (lo x) j l z i)
    (Spacing.parent (L J O k c (lo x) l z) D (midAt s i)) (signs σ i) T

def Counted (D T : Real M) (k c x t j l z σ : N M) :=
  Allocation.Safe J O D T k c x t j l z ∧
  ∃ r, r<Chunks.rows c (lo x) ∧ LocalPred M (Earned J O T k c x t j l z σ r) ∧
    Prediction.quota (plan c (lo x)).s ≤ tally (Earned J O T k c x t j l z σ r)
      (Schedule.lanes (plan c (lo x)).s) ∧
    ∀ i, i<Schedule.lanes (plan c (lo x)).s → Earned J O T k c x t j l z σ r i →
      ActualWin J O D T k c x t j l z σ i

theorem counted (obs : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))
    (v : Allocation.Safe J O D T k c x t j l z)
    (w : ∀ m, ¬Failed J O k c x t σ m T) :
    Counted J O D T k c x t j l z (look (look σ l) z) := by
  let q := lo x
  let s := Allocation.phase J O T q j
  let p := rankStart J O q j
  obtain ⟨r,b,g⟩ := right_track J O v.2
  have y := v.1.2.1
  have z' : j<blocks J q := by rw [blocks,node_id J v.1.1.1];exact y.2.1
  have h (m) : ¬Short J O k c x t l z s p (look (look σ l) z) m T :=
    fun a => w m ⟨j,z',l,z,⟨y.2.2,fun _ e => begun J O v.1 e⟩,a⟩
  exact ⟨v,r,b,creditD J O obs key k c x t l z s p (look (look σ l) z) r T,
    credits J O obs key b h,fun i a l => credit_win J O v.2 (le_of_lt a) (g i (le_of_lt a)) l⟩

include eq

theorem no_short (ad : AD M) (key : TLe C.K Y) (rand : MartinLof Y T)
    (sign : Computes C.o f) :
    let O := J.observer B v v' y'
    ∃ b, ∀ k, b≤k → ∀ c x t, AtCall J k c x t → Cut.Limit C.K (cutOf c) →
      ∀ m, ¬Failed J O k c x t (f (lo x)) m T := by
  intro O
  obtain ⟨b,g⟩ := trial_tail J O ad key y' rand sign
  refine ⟨b,fun k l c x t w lim m => ?_⟩
  obtain ⟨j,r⟩ := w.1
  have p := ll (J.increments k) (asVisit J r).low
  have z := g (lo x) (llt l (Sle.mp p)) m
  rw [exceptions_eq J O w] at z
  have h : Computes C.o (IU823FO.bit C.K) := y'.symm ▸ (show Computes (IU823FO.bit Y) _ from key)
  exact z (failed_price J v v' y' eq h w lim _ m)

theorem late_count (ad : AD M) (key : TLe C.K Y) (rand : MartinLof Y T)
    (sign : Computes C.o f) (h : Late J (J.observer B v v' y') D T) :
    let O := J.observer B v v' y'
    ∃ b, ∀ k, b≤k → ∃ c x t j l z, Counted J O D T k c x t j l z (look (look (f (lo x)) l) z) := by
  intro O
  have u : Computes C.o (IU823FO.bit C.K) := y'.symm ▸ (show Computes (IU823FO.bit Y) _ from key)
  obtain ⟨a,d⟩ := no_short J v v' y' eq ad key rand sign
  obtain ⟨b,w⟩ := Allocation.late_interval J ad B v v' y' key rand h
  refine ⟨a+b,fun k g => ?_⟩
  obtain ⟨c,x,t,j,l,z,p⟩ := w k (ll (leQ _ _) g)
  exact ⟨c,x,t,j,l,z,counted J O y' u p (d k (ll (leP _ _) g) _ _ _ p.1.1.1 p.1.1.2.2.1)⟩

end Book
end Visits
end MartinLR.Transfer
