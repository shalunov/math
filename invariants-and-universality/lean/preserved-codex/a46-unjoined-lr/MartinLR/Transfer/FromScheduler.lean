import MartinLR.Transfer.VisitSplit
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

open Engine
variable {A' T D : Real M} {b' Q u : Fn M}

/-- The first conclusion is an index for the menu of actual successor
defects. The second has closed successor descent on all late roots in
the very course created by the scheduler. -/
theorem from_scheduler (h : Full K) (l : TLe K w) (c : TLe (Cut.table K) w)
    (H : Catalogue w) (m : RandomMinimum (join w X) Z)
    (mark : degree (join (join w X) A₀) = degree (jump (join w X)))
    (above : TLe (join w X) A') (clk : Computes (IU823FO.bit A') f)
    (random : MartinLof A' Z) (stream : MartinLof (join (join w X) A₀) D)
    (bi : Inside b') (qi : Inside Q) (ui : Inside u)
    (coverage : H.Coverage X A₀ T D f b' Q u)
    (cost : Catalogue.WeightedCost w X b' Q u) :
    (∃ p g, Finite.Implements (join (join w X) A₀) p g ∧
      ∀ n, ∃ i, n<i ∧ Reports.Defect (Hierarchy.order h) g D T i) ∨
    ∃ e, (∀ d a, (∃ s, Schedule.First (join w X) e d a s) ↔ a ≤ Cubical.rank Z d) ∧
      ∃ (C : Course M) (J : Journal C (join w X) e)
        (y : C.o = IU823FO.bit (join (join w X) A₀)),
        C.K = K ∧ C.Z = Z ∧ C.P.descriptions = H.rows ∧ C.g = lists H.rows X ∧
        Engine.Effective C.P w e ∧ Reader.Positive w C.P.reader ∧
        Late J (J.observer H (join_l _ _) (join_r _ _) y) D T := by
  obtain ⟨e,q,C,J,y,k,z,a,b,g,v,s⟩ :=
    Schedule.Replay.scheduler h l c H m mark above clk random stream bi qi ui coverage cost
  subst K
  rcases alternatives J _ y s with ⟨p,u,d⟩|d
  · exact .inl ⟨p,_,u,d⟩
  exact .inr ⟨e,q,C,J,y,rfl,z,a,b,g,v,d⟩

end Visits
end MartinLR.Transfer
