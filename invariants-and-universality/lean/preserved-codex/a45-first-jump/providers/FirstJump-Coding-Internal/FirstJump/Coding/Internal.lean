import FirstJump.Coding.Internal.Filtration
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Coding.Internal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200
variable {s f : Fn M} {x y r t R : Real M} {n m d i j l k : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}
open IU8114 RR.Internal RR.Internal.Rounding
variable {a b c e p q u z w B : N M} {g h : Fn M}
variable {P Q : N M → Prop} {G : Γ → Fn M}
variable {H : N M → Real M → N M → Fn M}
variable {Z : N M → Real M} {Z' : Γ → N M → Real M}
open Listing.Lottery (Coins pile pile_card)
open Listing.Lottery.Grid (digit digit_get digitD draw_design)
open Listing.Lottery.Shift.Energy (point point_id point_eq pointD patch patch_bit patchD
  tickets ticket_card cond Measured Window)

variable {φ : Real M → N M} {c₀ : Coins m}

/-- A single coordinate of a stage, with x and the coefficient tape r fixed. -/
def column (H : N M → Real M → N M → Fn M) (d n q i : N M) (x r t : Real M) :=
  H n (vd (plan H) d x (join r t)) q i

theorem column_measured (a : GridDef H) (d n q i : N M) (x r : Real M) :
    Measured (column H d n q i x r) :=
  fun y => (a (Num.const n) (vdD (FnV.fixed (clock a).inside) (Num.const d)
    (RV.const x) ((RV.const r).join y)) (Num.const q)).call (Num.const i)

theorem column_window (a : GridDef H) (d n q i : N M) (x r : Real M) :
    Window (pos (plan H) d) (column H d n q i x r) :=
  fun _ _ h => congrArg (fun y => H n y q i) (settled (clock a) x r h).1

/-- The actual internal prefix conditioning operation on the A.4.3 fair space,
with the common scaling factor on both sides of the signed difference. -/
theorem signed_conditional (a : GridDef H) (d n q i : N M) (x r t : Real M)
    (c : Coins m) (w : c.width = pos (plan H) (S d)) :
    cond c (column H (S d) n q i x r) (pos (plan H) d) t =
        stretch (positive H d n q x r t i) (pos (plan H) d) ∧
    cond c (column H d n q i x r) (pos (plan H) d) t =
        stretch (negative H d n q x r t i) (pos (plan H) d) := by
  have e := (clock a).advance d
  have v := w.trans e
  have u := column_window a (S d) n q i x r
  rw [e] at u
  constructor
  · exact conditional_mass c v t (column_measured a _ _ _ _ _ _) u
  rw [(signed a d n q i x r t).2]
  exact conditional_mass c v t (column_measured a _ _ _ _ _ _)
    (fun _ _ h => column_window a _ _ _ _ _ _ _ _ (h.mono (leP _ _)))

theorem coding (a : Majorant H) :
    Clock (plan H) ∧
    (∃ b : Real M, ∀ x, TLe b x → ∀ R,
      IU823FO.degree (v (plan H) x R) = IU823FO.degree (join x R)) ∧
    (∀ d n, Later fun q => stretch (drift H d n q) d ≤ stretch (mass q) (width (plan H) d)) ∧
    (∀ d n q x r t, normOne q (positive H d n q x r t) (negative H d n q x r t) ≤ drift H d n q) ∧
    (∀ n p m, p < m → Later fun q =>
      stretch (tailCost H n p m q) p ≤ ev (stretch (mass q) (pos (plan H) m))) :=
  ⟨clock a.internal,degree _ (clock a.internal).inside,drift_bound a,
    conditioned_le a.internal,fun n _ _ l => summable a n l⟩

end FirstJump.Coding.Internal
