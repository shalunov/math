import MartinLR.Recovery.Variation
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

def SmallMeans (H : N M → Real M → N M → Fn M)
    (d n p : N M) (h z : Real M) :=
  ∀ i x r, Later fun k =>
    stretch (value H (plus d (ev i)) n k x r h z) p ≤
      stretch (pow (depth k)) (pos (strong H) (plus d (ev i)))

theorem small_means (a : GridTables T row) (v : Along T row h z)
    (t : ¬Excess (grid T row) d h n p z) :
    SmallMeans (grid T row) d n p h z := by
  intro i x r
  let H := grid T row
  let l := pos (strong H) (plus d (ev i))
  have b := small_start (d:=d) (p:=S p) (n:=n) a v (fun u => t (.inl u)) x r
  have y := calm_later (d:=d) (n:=n) (p:=S (S (S p))) a v (fun u => t (.inr u)) x r i
  apply (b.both y).map
  intro k e
  have w := variation_sum (i:=i) (d:=d) (p:=S p) (x:=x) (r:=r) (k:=k) a.terms e.2 (refl l)
  have c := scaled_low e.1 (position_le (strong_clock a.terms) (leP d (ev i)))
  unfold serial stage at w
  rw [p0,(IU823FO.cut_le _ _).mpr (refl l),stretch_zero] at w
  exact ll (stretch_mono _ (to_distance _ _)) (half_add c w)

theorem along_ae (ad : AD M) (a : GridTables T row)
    (u : ∀ d x r, Reliable (grid T row) T (vd (strong (grid T row)) d x r) h) :
    AE (Along T row h) := by
  let s := strong (grid T row)
  let c := strong_clock a.terms
  let F := fun i z => Converges (T (vertex s i)) (insert h z)
  have e : ChoiceDef M F := fun i z =>
    convergesD (a.names (vertexD c.inside i)) (insertD (RV.const _) z)
  have b : ∀ i, AE (F i) := fun i => (u (lo i) (stateX (hi i)) (stateR (hi i))).2
  intro j
  apply (ae_all ad e b j).sub
  intro z t q
  apply t
  intro d x r
  obtain ⟨i,p⟩ := vertex_at c d x r
  rw [←p]
  exact q i

end MartinLR.Recovery.Hidden
