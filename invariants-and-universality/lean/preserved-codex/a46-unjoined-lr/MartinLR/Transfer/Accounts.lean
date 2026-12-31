import MartinLR.Transfer.AllBets
import MartinLR.Transfer.ExcludeFirst
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open RR.Internal RR.Internal.Cubical
namespace Reports
variable {x y z r m U X O : Real M} {i j s n t w : N M} {a b c f : Fn M}

open IU8114.Finite
variable {e : N M} {T : Real M} {E : Real M → Prop}

open MartinLR.Hyp Pool Hierarchy
open MartinLR.Grid Schedule Schedule.Replay
open Visits.Book.Slots
variable {K : Real M} {G : FirstJump.AttainmentInternal.Graph M}
variable {F : Real M → M.obj} {D d u v A₀ : Real M}


def Account (K d : Real M) (e : N M) (D T : Real M) :=
  ∃ w X j, ∃ H : Catalogue w, ∃ C : Course M, ∃ J : Journal C (join w X) j,
    ∃ Y A₀, ∃ v : TLe (join w X) Y, ∃ a : TLe A₀ Y, ∃ y : C.o=IU823FO.bit Y,
      C.K=K ∧ degree Y=degree d ∧ C.g=lists H.rows X ∧
      Implements d e (Visits.Book.Slots.report J (J.observer H v a y)) ∧
      Visits.Late J (J.observer H v a y) D T

def Occurs (K : Real M) (G : FirstJump.AttainmentInternal.Graph M)
    (F : Real M → M.obj) (x r : Real M) (e : N M) :=
  ∃ a t A D, Marks.Minimum (joined K) (G x r) (join a t) ∧
    MartinLof (join x r) (join a t) ∧ F (join x r)=degree A ∧ TLe D A ∧
    Account K (join (join x a) r) e D t

theorem Account.total (a : Account K d e D T) : ∃ g, Implements d e g := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,_⟩ := a
  exact ⟨_,w⟩

theorem Account.properties (h : Full K) (l : TLe K d)
    (a : Account K (join d r) e D T) (L : Slots x d E e) (p : E r) :
    StrictAtRandom (order h).rows (join d r) (Visits.Book.Slots.Joint.graph L K r) ∧
    Inverse.Cost (Visits.Book.Slots.Joint.graph L K r) 1 := by
  obtain ⟨w,X,j,H,C,J,Y,A₀,v,a,y,rfl,b,g,m,_⟩ := a
  have key : Computes C.o (IU823FO.bit C.K) := by
    rw [y]
    exact l.trans ((join_l _ _).trans ((degree_eq _ _).mp b).2)
  exact ⟨Visits.Book.Slots.Joint.graph_strict J v a y g key L p m,
    Visits.Book.Slots.Joint.graph_cost J v a y g key L p m⟩

theorem Account.wins (ad : AD M) (l : TLe K d) (a : Account K (join d r) e D T)
    (L : Slots x d E e) (p : E r) (actual : Visits.Book.Slots.Joint.graph L K r z T)
    (input : MartinLof (join d r) z) (output : MartinLof (join d r) T)
    (f : Real M) (i n : N M)
    (right : ∀ m, n≤m → Agree (Forecast.guess L f i m (Cyl r (L.pos m))) D (L.len m)) :
    Prediction.Exceptional (Forecast.bets L K z f Signs.wager) (Forecast.bets L K z f Signs.predict) r := by
  obtain ⟨w,X,j,H,C,J,Y,A₀,v,a,y,rfl,b,g,m,t⟩ := a
  obtain ⟨b₁,b₂⟩ := (degree_eq _ _).mp b
  have key : Computes C.o (IU823FO.bit C.K) := by
    rw [y]
    exact l.trans ((join_l _ _).trans b₂)
  have s : Computes C.o (Visits.Book.Slots.Joint.sign L r) := by
    rw [y]
    exact Computes.trans b₂ (Visits.Book.Slots.Joint.signAt L r)
  exact Forecast.exceptional J v a y g key L p m actual input s right ad (random_lower b₁ output) t
end Reports
end MartinLR.Transfer
