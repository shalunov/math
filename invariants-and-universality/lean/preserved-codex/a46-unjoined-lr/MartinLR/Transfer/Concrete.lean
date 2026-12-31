import MartinLR.Transfer.DrawBits
import MartinLR.Transfer.ReportedSplit
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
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

def Rolled (D T : Real M) (k : N M) :=
  ∃ c x t, AtLimit J O (Occupation J (roll J O T)) D T k c x t ∧
    span J O.width k ≤ beginAt J O (lo x) ∧
    ∃ a, ∃ h : Computes C.o a, Branches J k c x t a ∧
      PriceBound J O (data J O h.1 T k c (lo x)) k c (lo x) ∧
      Alternative J O (data J O h.1 T k c (lo x)) D k c (lo x) (roll J O T (lo x))

theorem rolled (H : Catalogue w) (u : TLe (join w X) Y) (a : TLe A₀ Y)
    (y : C.o=IU823FO.bit Y) (h : Late J (J.observer H u a y) D T) :
    ∃ b, ∀ k, b≤k → Rolled J (J.observer H u a y) D T k := by
  let O := J.observer H u a y
  obtain ⟨b,q⟩ := late_grid J H u a y h
  refine ⟨b,fun k v => ?_⟩
  obtain ⟨c,x,t,l,f,g,d,p,r⟩ := q k v _ (occupationD J (rollIn J O y T))
  exact ⟨c,x,t,l,after_observations J O y l.1,f,g,d,p,
    r _ (drawn J (rollBox J O y T) l.1)⟩

theorem from_residual {F : Real M → M.obj} {Z : Real M} (h : Residual F K Z) :
    ∃ w X A a T D, Z=join w X ∧ F Z=degree A ∧
    Marks.RandomMark Z (Hierarchy.joined K) (join a T) ∧
    degree (join Z a)=degree (jump Z) ∧ MartinLof (join Z a) D ∧ TLe D A ∧
    ∃ e, ∃ H : Catalogue w, ∃ C : Course M, ∃ J : Journal C (join w X) e,
      ∃ y : C.o=IU823FO.bit (join (join w X) a), C.K=K ∧
      ∃ b, ∀ k, b≤k → Rolled J (J.observer H (join_l _ _) (join_r _ _) y) D T k := by
  obtain ⟨w,X,A,a,T,D,e,v,m,r,d,q,i,H,C,J,y,k,l⟩ := h
  exact ⟨w,X,A,a,T,D,e,v,m,r,d,q,i,H,C,J,y,k,rolled J H _ _ y l⟩

end Visits
end MartinLR.Transfer
