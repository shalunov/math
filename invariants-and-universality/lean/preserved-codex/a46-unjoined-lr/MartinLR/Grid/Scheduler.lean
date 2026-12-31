import MartinLR.Grid.Local
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 315000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

open FirstJump.Minima.Internal
variable {A₀ A' T D : Real M} {b' Q u : Fn M}

/-- Deterministic scheduling from the fixed dyadic cost version of clauses
(1) and (2). The reported observer uses exactly the constructed reader's
catalogue and the journal of the same deterministic course. -/
theorem scheduler (h : Full K) (l : TLe K w) (c : TLe (Cut.table K) w)
    (H : Catalogue w) (m : RandomMinimum (join w X) Z)
    (mark : degree (join (join w X) A₀) = degree (jump (join w X)))
    (above : TLe (join w X) A') (clk : Computes (IU823FO.bit A') f)
    (random : MartinLof A' Z) (stream : MartinLof (join (join w X) A₀) D)
    (bi : Inside b') (qi : Inside Q) (ui : Inside u)
    (coverage : H.Coverage X A₀ T D f b' Q u)
    (cost : Catalogue.WeightedCost w X b' Q u) :
    ∃ e, (∀ d a, (∃ s, First (join w X) e d a s) ↔ a ≤ rank Z d) ∧
      ∃ (C : Course M) (J : Journal C (join w X) e)
        (y : C.o = IU823FO.bit (join (join w X) A₀)),
        C.K = K ∧ C.Z = Z ∧ C.P.descriptions = H.rows ∧ C.g = lists H.rows X ∧
        Effective C.P w e ∧ Reader.Positive w C.P.reader ∧
        J.Scheduled K D T (J.observer H (join_l _ _) (join_r _ _) y) := by
  obtain ⟨e,cut,C,J,y,kEq,zEq,gEq,cfg,eq,r⟩ := producer h l c H m mark above clk random stream
  exact ⟨e,cut,C,J,y,kEq,zEq,gEq,by rw [eq,gEq],cfg,Engine.positive cfg,
    r T (Catalogue.fixed bi qi ui coverage cost)⟩

end Schedule.Replay
end MartinLR.Grid
