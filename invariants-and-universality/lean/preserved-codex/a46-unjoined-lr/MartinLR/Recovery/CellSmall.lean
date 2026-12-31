import MartinLR.Recovery.MeanCauchy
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

theorem find_small {F₀ : N M → Prop} (v : ¬Later F₀) (i : N M) : ∃ k, i ≤ k ∧ ¬F₀ k := by
  apply Classical.byContradiction
  intro u
  exact v ⟨i,fun k e => not_not.mp fun z => u ⟨k,e,z⟩⟩

theorem cell_small (a : GridTables T row) (v : Converges (T y) (insert h z))
    (u : ¬Later fun k => startCut (grid T row) y h n (S p) k z) :
    Later fun k => ¬ startCut (grid T row) y h n p k z := by
  obtain ⟨l,t⟩ := cell_cauchy a v n (S p)
  obtain ⟨k,e,w⟩ := find_small u l
  refine ⟨k,fun j r => ?_⟩
  have b : stretch (grid T row n y (depth k) (cutIndex h z k)) (S p) ≤ pow (depth k) :=
    (total _ _).resolve_right w
  have s := recode_below (p:=S p) (i:=grid T row n y (depth k) (cutIndex h z k)) (j:=0) (depth_le r) (by rw [stretch_zero];exact b)
  rw [stretch_zero] at s
  have c := t k e j r
  rw [distance_symm] at c
  exact nlt (ll (stretch_mono _ (to_distance _ _)) (half_add s c))

theorem small_start (a : GridTables T row) (v : Along T row h z)
    (u : ¬HighStart (grid T row) d h n (S p) z) (x r : Real M) :
    Later fun k => stretch (value (grid T row) d n k x r h z) p ≤
      stretch (pow (depth k)) (pos (strong (grid T row)) d) := by
  let H := grid T row
  let l := pos (strong H) d
  let y := fun i => vd (strong H) d x (join r (point (fair l) i))
  let F := fun i k => ¬startCut H (y i) h n p k z
  have t : Binary F := fun i k => (startCutD a.terms
    (vdD (FnV.fixed (strong_clock a.terms).inside) (Num.const _) (RV.const _)
      ((RV.const _).join (pointD (fair l) i))) h (Num.const _) (Num.const _) k (RV.const _)).neg
  have b : ∀ i, i < pow l → Later (F i) := fun i _ =>
    cell_small a (v d x _) (fun q => u ⟨_,_,q⟩)
  apply (finite_later t (pow l) b).map
  intro k e
  have m := measured_in (fair l) (actualM a.terms d n (depth k) (cutIndex h z k) x r)
  unfold value raw fairSum
  rw [←sum_scale m,←sum_const (pow _)]
  exact sum_le (scale_in m p) (const_in _) (fun i t => (total _ _).resolve_right (e i t))

end MartinLR.Recovery.Hidden
