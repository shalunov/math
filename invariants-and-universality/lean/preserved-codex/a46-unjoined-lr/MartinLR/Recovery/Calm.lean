import MartinLR.Recovery.Gentle
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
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

open Consumer Chart
open FirstJump.Majorants.Internal (Converges quoteD limitD)
open FirstJump.Majorants.Internal.L2 (Band band_side approx approxW Graph grid)
variable {T : Real M → Fn M} {row : Fn M}

variable {Q₁ : Γ → N M}

theorem valueD (a : GridDef H) (d : Num A I) (n : N M) (k : Num A J) (x r h z : Real M) :
    Num A (fun v => value H (I v) n (J v) x r h z) := by
  let c := FnV.fixed (A:=A) (strong_clock a).inside
  let p := (c.call d).lo
  let t := sampleD ((wordsD p.up).look (Num.norm (V.last A)))
  exact sumD (F:=fun v i => actual H (I v) n (depth (J v)) (cutIndex h z (J v)) x r
      (point (fair (pos (strong H) (I v))) i)) (powerD p)
    ((a (Num.const _) (vdD c.up d.up (RV.const x) ((RV.const r).join t))
      (depthD k.up)).call (cutIndexD h (RV.const z) k.up))

theorem gentleD (a : GridDef H) (x r h z : Real M) (d : Num A I)
    (n : N M) (p : Num A K) (k : Num A J) :
    D A (fun v => Gentle H x r h z (I v) n (K v) (J v)) := by
  let c := FnV.fixed (A:=A) (strong_clock a).inside
  let l := valueD a d.s n k x r h z
  let u := valueD a d n k x r h z
  exact (stretchD (absD l (stretchD u (c.call d).hi.lo)) p).le
    (stretchD (powerD (depthD k)) (c.call d.s).lo)

def Calm (H : N M → Real M → N M → Fn M)
    (x r h z : Real M) (d n p j k : N M) :=
  Gentle H x r h z (plus d (ev j)) n (plus p j) k ∧
  Gentle H x r h z (plus d (S (ev j))) n (plus p j) k

theorem calm_later (a : GridTables T row) (v : Along T row h z)
    (t : ¬HighTail (grid T row) d h n (S p) z) (x r : Real M) (i : N M) :
    Later fun k => ∀ j, j < i → Calm (grid T row) x r h z d n p j k := by
  have b : Binary (Calm (grid T row) x r h z d n p) := fun j k =>
    (gentleD a.terms x r h z ((Num.const _).add (j.add j)) n ((Num.const p).add j) k).and
    (gentleD a.terms x r h z ((Num.const _).add (j.add j).s) n ((Num.const p).add j) k)
  apply finite_later b
  intro j _
  have w : ¬HighPair (grid T row) d h n (S p) j z := fun y => t ⟨j,y⟩
  rw [HighPair,sp] at w
  exact (small_step a v (fun u => w (.inl u)) x r).both
    (small_step a v (fun u => w (.inr u)) x r)

end MartinLR.Recovery.Hidden
