import MartinLR.Transfer.VisitDefect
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

theorem right_end {p d a : N M} (l : p≤d) (u : a ≤ Cubical.rank Z d) :
    Schedule.Before d (S a) p (S (Cubical.rank Z p)) := by
  obtain ⟨b,rfl⟩ := apart l
  have g : Cubical.rank Z (plus p b) < stretch (S (Cubical.rank Z p)) b :=
    (total _ _).resolve_left (fun e => (nlt ((rankLe _ _ _ _).mp e) (next _)))
  unfold Schedule.Before
  rw [comm p b,stretch_assoc]
  exact stretch_mono _ (Sle.mpr (llt u g))

theorem root_share (l : i ≤ J.last k) :
    share J k (J.board k).top i=J.amount k i := by
  apply ite_eq_left
  unfold Within
  rw [Board.rootDepth,Board.rootAddr]
  have v := J.known l
  refine ⟨v.2.2.1,?_⟩
  rw [J.originEq]
  exact right_end (ll (leP _ _) v.2.1) v.1

theorem root_value (k : N M) (D : Real M) :
    valAt J O k (J.board k).top D =
      weighted (J.last k) (J.amount k) (O.values (J.board k).idAt D) := by
  funext T
  have s : Scalar (O.values (J.board k).idAt D) := O.scalar (J.board k).idPC.1 D
  apply sigma_eq (scalar_in (scalar_weight (shareIn J k (J.board k).top) s) T)
    (scalar_in (scalar_weight (J.amountPC k).1 s) T)
  intro i l
  rw [root_share J (le_of_lt l)]

theorem root_fails (v : J.FailsAt C.K D T O k) :
    Fails J O D T k (J.board k).top := by
  rw [Fails,root_value,price,size,Board.rootDepth]
  have c : cutOf (J.board k).top=0 := by
    simp only [cutOf,Board.top,Walk.root,Walk.node,lo_cp]
  have r : Walk.exponent (J.board k).top=(J.board k).exp := by
    simp only [Walk.exponent,Board.top,Walk.root,Walk.node,lo_cp,hi_cp]
  rw [c,r]
  exact v _ (pow_pos _) (coins J O k)

theorem late_roots (h : J.Scheduled C.K D T O) :
    ∃ b, ∀ k, b ≤ S k → Fails J O D T k (J.board k).top ∧
      ∀ i, i ≤ J.last k → Journal.SucceedsAt C.K D O ((J.board k).idAt i) := by
  obtain ⟨b,q,_⟩ := h
  exact ⟨b,fun k p => ⟨root_fails J O (q k p).1,(q k p).2⟩⟩

end Visits
end MartinLR.Transfer
