import MartinLR.Transfer.Exceptional
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 390000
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

theorem word_eq (l : j<J.last k) (e : Agree T T' (span J O.width k))
    (β w : N M) : wordMass J O k β j w T=wordMass J O k β j w T' := by
  let d := (J.board k).idAt j
  unfold wordMass Schedule.score
  apply congrArg (Energy.mass _)
  funext z
  have p : LocalPred M (Cut.mask C.K β) := Cut.maskD _ _
  have v : Agree (fill (Cut.mask C.K β) T z) (fill (Cut.mask C.K β) T' z) (O.clopen.width d) := by
    intro i h
    rw [fill_bit p,fill_bit p,e _ (tll h (small J O.wPC.1 l))]
  unfold d at v
  simp only [Clopen.hit,Clopen.raw,cyl_eq v]

theorem resampled_window (e : Agree T T' (span J O.width k)) (D : Real M) (c q i β : N M) :
    resampled J O D T k c q i β=resampled J O D T' k c q i β := by
  apply sigma_eq (termIn J O _ _ _ _ _ _ _) (termIn J O _ _ _ _ _ _ _)
  intro j l
  rw [word_eq J O l e]

theorem score_eq (h : Inside a) (e : Agree T T' (span J O.width k)) (c q : N M) :
    (data J O h T k c q).score=(data J O h T' k c q).score := by
  funext D i
  change erased J O a D T _ _ _ _=erased J O a D T' _ _ _ _
  unfold erased ownMass
  simp only [resampled_window J O e]

theorem trace_eq (h : Inside a) (e : Agree T T' (span J O.width k)) (c q : N M) :
    (data J O h T k c q).book.trace=(data J O h T' k c q).book.trace := by
  funext z i
  apply congrArg (fun W => Grid.flat (J.last k) (capacity J O k) W (hi z))
  funext j w
  unfold Tables.witness
  rw [score_eq J O h e]

theorem weight_eq (h : Inside a) (e : Agree T T' (span J O.width k)) (c q i : N M)
    (l : j<J.last k * capacity J O k) :
    (data J O h T k c q).book.weight i j=(data J O h T' k c q).book.weight i j := by
  obtain ⟨r,b,w,g,rfl⟩ := decompose l
  refine Eq.trans ((data J O h T k c q).slot_weight i b g) (Eq.trans ?_
    ((data J O h T' k c q).slot_weight i b g).symm)
  exact congrArg (fun t => portion J k c q i r*t) (word_eq J O b e (cutOf c) w)

theorem error_eq (h : Inside a) (e : Agree T T' (span J O.width k)) (c q w : N M) :
    ErrorAt J O h k c q T w ↔ ErrorAt J O h k c q T' w := by
  let L := (plan c q).layout
  let B := fun T => (data J O h T k c q).book
  have r (v r n : N M) : L.debt (B T) v r n w=L.debt (B T') v r n w := by
    unfold Layout.debt
    apply congrArg (sigma _)
    funext i
    have d (y) : Inside (fun j => L.bill (B y) v r n i j w) :=
      graph_exists (L.billD (B y) v r n (Num.const _) (Num.norm (V.root M)) (Num.const _))
    apply sigma_eq (n:=J.last k * capacity J O k) (d T) (d T')
    intro j l
    unfold Layout.bill B
    rw [weight_eq J O h e _ _ _ l,trace_eq J O h e]
  unfold ErrorAt Limit.Error Layout.Exception Layout.Loss
  rw [r]

end Visits
end MartinLR.Transfer
