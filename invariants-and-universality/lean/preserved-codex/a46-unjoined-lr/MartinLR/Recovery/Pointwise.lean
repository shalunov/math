import MartinLR.Recovery.SplitSum
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 180000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Signed
variable {H : N M → Real M → N M → Fn M} {m₀ : N M}

open Listing.Lottery.Shift
variable {h : Real M}

open Listing.Lottery (Coins pile pile_card)
open Listing.Lottery.Grid (digit digit_get digitD draw_design)
open Listing.Lottery.Shift.Energy (Measured Window point_eq point_id pointD)
open FirstJump.Coding.Internal (fair)
variable {φ : Real M → N M} {δ : N M}

def actual (H : N M → Real M → N M → Fn M) (d n q i : N M) (x r t : Real M) :=
  H n (vd (strong H) d x (join r t)) q i

theorem actualM (a : GridDef H) (d n q i : N M) (x r : Real M) :
    Measured (actual H d n q i x r) := fun t =>
  (a (Num.const _) (vdD (FnV.fixed (strong_clock a).inside) (Num.const _)
      (RV.const _) ((RV.const _).join t)) (Num.const _)).call (Num.const _)

theorem actualW (a : GridDef H) (d n q i : N M) (x r : Real M) :
    Window (pos (strong H) d) (actual H d n q i x r) := by
  intro t u v
  unfold actual
  rw [(settled (strong_clock a) x r v).1]

def positiveAt (H : N M → Real M → N M → Fn M) (d n q i : N M) (x r t : Real M) :=
  let s := strong H
  accum (fun j => actual H (S d) n q i x r (extTape t (pos s d) (width s d) j))
    (pow (width s d))

theorem change_rep (a : GridDef H) (d n q i k : N M) (x r t : Real M)
    (z : parentAt d (historyAt H d) k = vd (strong H) d x (join r t))
    (v : FirstJump.Coding.Internal.bitAt d (historyAt H d) k = bit (stream x (join r t)) d) :
    distance (positiveAt H d n q i x r t)
      (stretch (actual H d n q i x r t) (width (strong H) d)) =
      changeAt H d (historyAt H d) k q n i := by
  let s := strong H
  let y := join r t
  have u := strong_clock a
  have f : positiveAt H d n q i x r t = FirstJump.Coding.Internal.rows H
      (children (vd s d x y) d (bit (stream x y) d) (atDepth H d)) n q (pow (width s d)) i := by
    apply sum_eq (byIndex a (nextSeq u.inside d x r t) n q i) (byIndex a
      (kids (vd s d x y) d (bit (stream x y) d) (atDepth H d)) n q i)
    intro j hj
    exact congrArg (fun z => H n z q i) (sampled_vertex u x r t d _ (strong_table H d) hj)
  rw [f,←sum_const (actual H d n q i x r t)]
  unfold changeAt
  rw [z,v,←strong_width]
  rfl

theorem state_at (a : GridDef H) (d : N M) (x r t : Real M) :
    ∃ k, k < pow (spanBits d (historyAt H d)) ∧ ∀ n q i,
      distance (positiveAt H d n q i x r t)
        (stretch (actual H d n q i x r t) (width (strong H) d)) =
      changeAt H d (historyAt H d) k q n i := by
  let s := strong H
  let w := historyAt H d
  let y := join r t
  have l : Level (ev (pos s d)) (stateWord s d x y) := ⟨_,rfl⟩
  have e : spanBits d w = ev (pos s d) := by
    unfold s strong
    rw [pos_eq]
    rfl
  let k := FirstJump.Coding.Internal.slot (ev (pos s d)) (stateWord s d x y)
  have b : atom d w k = stateWord s d x y := by rw [atom,e];exact (FirstJump.Coding.Internal.slot_spec l).2
  have u := strong_clock a
  have c := (state_rep u d x y).2
  have z : parentAt d w k = vd s d x y := by
    rw [parentAt,b,stateParent]
    unfold w historyAt
    rw [stage_history (clockStep (issueD a))]
    exact c.1
  have v : FirstJump.Coding.Internal.bitAt d w k = bit (stream x y) d :=
    by rw [FirstJump.Coding.Internal.bitAt,b];exact c.2
  refine ⟨k,show k < pow (spanBits d w) by rw [e];exact (FirstJump.Coding.Internal.slot_spec l).1,
    fun n q i => ?_⟩
  exact change_rep a d n q i k x r t z v

theorem conditional_le (a : GridDef H) (d n q i : N M) (x r t : Real M) :
    distance (positiveAt H d n q i x r t)
      (stretch (actual H d n q i x r t) (width (strong H) d)) ≤ weights H d (S n) q i := by
  obtain ⟨k,l,u⟩ := state_at a d x r t
  rw [u n q i]
  have f : Inside (fun l => changeAt H d (historyAt H d) k q l i) := graph_exists (changeD a (Num.const d) (Num.const (historyAt H d)) (Num.const k)
    (Num.const q) (Num.norm (V.root M)) (Num.const i))
  have g : Inside (stack H d (historyAt H d) (S n) q i) := graph_exists (stackD a (Num.const d) (Num.const (historyAt H d)) (Num.const (S n))
    (Num.const q) (Num.const i) (Num.norm (V.root M)))
  exact ll (b:=stack H d (historyAt H d) (S n) q i k) (one_term f (next n)) (one_term g l)

end MartinLR.Recovery.Hidden
