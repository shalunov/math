import MartinLR.Grid.Threshold
import FirstJump.Minima.Internal.Jump
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 370000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

open FirstJump.Minima.Internal
variable {A₀ A' T D : Real M}

/-- A report is fixed from the order, minimum and support descriptions.
The suffix and the price and timing witnesses are not parameters of its
evaluator. The cut inequalities use the very same marked-row observer. -/
def Conclusion (K w X Y Z : Real M) (H : Catalogue w) (A₀ D : Real M) (clock : Fn M)
    (u : TLe (join w X) Y) (a : TLe A₀ Y) :=
  ∃ e, (∀ d i, (∃ s, First (join w X) e d i s) ↔ i ≤ rank Z d) ∧
    ∃ (C : Course M) (J : Journal C (join w X) e) (y : C.o = IU823FO.bit Y),
      C.K = K ∧ C.Z = Z ∧ C.P.descriptions = H.rows ∧ Effective C.P w e ∧
      C.g = lists C.P.descriptions X ∧
      ∀ T, H.Inputs X A₀ T D clock → J.Scheduled K D T (J.observer H u a y)

/-- Schedule with a report oracle above the tape, the minimum and
the marked row. The heights, histories and thresholds are all in M. -/
theorem schedule (h : Full K) (l : TLe K w) (c : TLe (Cut.table K) w)
    (H : Catalogue w) (m : RandomMinimum (join w X) Z)
    (u : TLe (join w X) Y) (a : TLe A₀ Y) (z : TLe Z Y)
    (above : TLe (join w X) A') (clk : Computes (IU823FO.bit A') f)
    (random : MartinLof A' Z) (stream : MartinLof Y D) :
    Conclusion K w X Y Z H A₀ D f u a := by
  obtain ⟨e,cut,est⟩ := bounds h m above clk random stream
  obtain ⟨C,J,kEq,zEq,y,gEq,cfg,eq⟩ := actual h l c u z cut H.rowsPC
  refine ⟨e,cut,C,J,y,kEq,zEq,gEq,cfg,eq,fun T data => ?_⟩
  obtain ⟨W,wPC,semi,r⟩ := est C.P.reader (Engine.positive cfg)
  obtain ⟨B,prices⟩ := data W wPC semi
  obtain ⟨b,t⟩ := r (J.observer H u a y) B
  apply J.root_leaf _ _ _ _ b
  intro k v
  refine ⟨?_,(t _ v).2⟩
  obtain ⟨q,b',Q,pos,bi,qi,d,cost⟩ := prices (J.horizon k)
  have raw := J.raw u a y cfg clk.1 bi qi pos d
  rw [zEq] at raw
  exact (t _ v).1 _ _ _ raw (J.appears cfg eq _ _ _ _ _ _ _ _) (fun _ _ => rfl)
    (J.prices (semi X) bi qi cost)

/-- Scheduling in the printed situation dᵤ = u ⊕ a₀ ≡ u′.
The minimum is obtained below dᵤ by the existing A.4.5 jump calculation. -/
theorem producer (h : Full K) (l : TLe K w) (c : TLe (Cut.table K) w)
    (H : Catalogue w) (m : RandomMinimum (join w X) Z)
    (mark : degree (join (join w X) A₀) = degree (jump (join w X)))
    (above : TLe (join w X) A') (clk : Computes (IU823FO.bit A') f)
    (random : MartinLof A' Z) (stream : MartinLof (join (join w X) A₀) D) :
    Conclusion K w X (join (join w X) A₀) Z H A₀ D f (join_l _ _) (join_r _ _) := by
  have z : TLe Z (join (join w X) A₀) :=
    (join_r (join w X) Z).trans (((degree_eq _ _).mp (m.jump.trans mark.symm)).1)
  exact schedule h l c H m _ _ z above clk random stream
end Schedule.Replay
end MartinLR.Grid
