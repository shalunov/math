import MartinLR.Transfer.TrackInfo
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

def Matching (k c q l z s r i : N M) (T : Real M) (j : N M) :=
  j<Chunks.rows c q ∧ pick J O k c q l z s i j T=track J O k c q l z s r T i

def Eligible (k c q l z s r i : N M) (T : Real M) :=
  track J O k c q l z s r T i≠0 ∧ ∃ j, Matching J O k c q l z s r i T j

def digitAt (c q p i : N M) := p+i*Allocation.rankBits (plan c q).s
def sampleRank (c q p i : N M) := Register.reading (digitAt c q p i) (Allocation.rankBits (plan c q).s)
def refineAt (a : Fn M) (k c q l z s i m : N M) (T : Real M) :=
  Register.encode C.K (slice J a k c q l z s i) (span J O.width k) (span J O.width k+m) T

def Award (a : Fn M) (k c q l z s p r i m : N M) (sign : Prop) (T : Real M) :=
  let u := track J O k c q l z s r T i
  ¬Eligible J O k c q l z s r i T ∨
    sampleRank c q p i T=minim (Matching J O k c q l z s r i T) ∧
    Mesh.Trial.PaidAt (sizeAt J O a k c q l z s i) (span J O.width k) (Rates.invDelta (plan c q).s)
      (function J O a k c q l z s i u T) (choice J O a k c q l z s i u T)
      sign m (refineAt J O a k c q l z s i m T)

def Credit (a : Fn M) (k c q l z s p r i : N M) (sign : Prop) (T : Real M) :=
  let u := track J O k c q l z s r T i
  ¬Eligible J O k c q l z s r i T ∨
    sampleRank c q p i T=minim (Matching J O k c q l z s r i T) ∧
    paid J O a k c q l z s i u sign T

theorem matchingD (k c q l z s r i : N M) (T : Real M) :
    LocalPred M (Matching J O k c q l z s r i T) :=
  fun j => (j.lt (Num.const _)).and
    ((pickD J O k c q l z s (Num.const _) j (RV.const _)).eq (Num.const _))

theorem award_iff (u : Inside a) (k c q l z s p r i : N M) (sign : Prop) (T : Real M) :
    Credit J O a k c q l z s p r i sign T ↔ ∀ m, Award J O a k c q l z s p r i m sign T := by
  by_cases h : Eligible J O k c q l z s r i T
  · simp only [Credit,Award,h,not_true_eq_false,false_or,paid,
      Mesh.Trial.read_iff (functionIn J O u _ _ _ _ _ _ _ _ _) (delta c q) sign]
    exact ⟨fun e m => ⟨e.1,e.2 m⟩,fun e => ⟨(e 0).1,fun m => (e m).2⟩⟩
  simp only [Credit,Award,h,not_false_eq_true,true_or]
  exact ⟨fun _ _ => trivial, fun _ => trivial⟩

theorem award_le (u : Inside a) {sign : Prop} (e : m≤h)
    (w : Award J O a k c q l z s p r i h sign T) : Award J O a k c q l z s p r i m sign T := by
  rcases w with x|⟨b,t⟩
  · exact .inl x
  exact .inr ⟨b,Mesh.Trial.read_le (B:=extract J O a k c q l z s i T)
    (functionIn J O u _ _ _ _ _ _ _ _ _) (delta c q) _ e t⟩

theorem credit_win (h : Signs.Interval (L J O k c q l z) (names J O k c q l z T)
    (Chunks.valid J O k c q l z T) n (Chunks.rows c q) (Chunks.offset c q) s D)
    (g : i≤n) (v : track J O k c q l z s r T i=Spacing.parent (L J O k c q l z) D (midAt s i))
    {sign : Prop} (w : Credit J O a k c q l z s p r i sign T) :
    Wins J O a k c q l z s i (pick J O k c q l z s i (sampleRank c q p i T) T)
      (Spacing.parent (L J O k c q l z) D (midAt s i)) sign T := by
  obtain ⟨j,b,m⟩ := track_present J O h g
  have e : Eligible J O k c q l z s r i T :=
    ⟨by rw [v];exact sn _,j,b,m.trans v.symm⟩
  obtain ⟨y,f⟩ := w.resolve_left (fun d => d e)
  have h' := (min_spec (matchingD J O k c q l z s r i T) e.2).1.2
  rw [y,h']
  exact .inr ⟨v,f⟩

end Book
end Visits
end MartinLR.Transfer
