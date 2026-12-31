import MartinLR.Weave
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Time
open Classical Computes
open MartinLR.Hyp (Full)
open FirstJump.Majorants.Internal
open FirstJump.Majorants.Internal.L2 (list)
open FirstJump.Internal.Shifted (tables AE)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution MartinLR.Rates
open MartinLR.Recovery.Hidden
open FirstJump.Coding.Internal
open Rounding
open RR.Internal.Listing.Lottery.Grid (digit digit_get digitD draw_design)
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M}
variable {a b c d e i j n q g w k l p h L B d' k' : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K I₁ I₂ I₃ I₄ I₅ : Γ → N M}
variable {f u₀ t₀ : Fn M} {K₀ : Real M} {v₀ : Full K₀}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
variable {G V : Real M → N M} {H : N M → Real M → N M → Fn M}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5800
variable {a' b' : N M}


def change (H : N M → Real M → N M → Fn M) (d n q j i : N M) :=
  let w := pastRows H d
  let y := parentAt d w i
  let t := children y d (FirstJump.Coding.Internal.bitAt d w i) (chosen H d w)
  let p := pow (FirstJump.Coding.Internal.bits d w)
  distance (FirstJump.Coding.Internal.rows H t n q p j)
    (FirstJump.Coding.Internal.rows H (fun _ => y) n q p j)

theorem changeD (a : GridDef H) (d : Num C I) (n : Num C J) (q : Num C K)
    (j : Num C I₁) (i : Num C I₂) :
    Num C (fun z => change H (I z) (J z) (K z) (I₁ z) (I₂ z)) :=
  let w := pastD a d
  let y := parentD d w i
  let k := powerD (FirstJump.Coding.Internal.bitsD d w)
  absD ((FirstJump.Coding.Internal.rowsD a (kidsD y d (bitAtD d w i)
    (chosenD a d w)) n q k).call j)
    ((FirstJump.Coding.Internal.rowsD a (sameD y) n q k).call j)

def weight (H : N M → Real M → N M → Fn M) (d n q j : N M) :=
  accum (change H d n q j) (pow (spanBits d (pastRows H d)))

theorem weightD (a : GridDef H) (d : Num C I) (n : Num C J) (q : Num C K) (j : Num C I₁) :
    Num C (fun z => weight H (I z) (J z) (K z) (I₁ z)) :=
  sumD (F:=fun z => change H (I z) (J z) (K z) (I₁ z)) (powerD (spanD d (pastD a d)))
    (changeD a d.up n.up q.up j.up (Num.norm (V.last C)))

theorem weight_in (a : GridDef H) (d n q : N M) : Inside (weight H d n q) :=
  graph_exists (weightD a (Num.const _) (Num.const _) (Num.const _) (Num.norm (V.root M)))

theorem weight_sum (a : GridDef H) (d n q : N M) :
    accum (weight H d n q) (pow q) = drift H d n q :=
  exchange (T:=change H d n q) (fun j i => changeD a (Num.const _) (Num.const _) (Num.const _) j i)
    (pow q) (pow (spanBits d (pastRows H d)))

theorem charge (a : GridDef H) (d n q j : N M) (x r t : Real M) :
    distance (positive H d n q x r t j) (negative H d n q x r t j) ≤ weight H d n q j := by
  obtain ⟨l,e,b⟩ := index_spec a d x (join r t)
  have v : Inside (change H d n q j) :=
    graph_exists (changeD a (Num.const _) (Num.const _) (Num.const _) (Num.const _) (Num.norm (V.root M)))
  have y := one_term v l
  unfold change at y
  dsimp only at y
  rw [e,b] at y
  rw [positive_eq a,negative,width_plan]
  exact y

end MartinLR.Time
