import MartinLR.TimeRefresh
import MartinLR.TimeWeight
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

open MartinLR.Signed (pad schedule orderGrid pad_def)
open MartinLR.Tables (entry sizeAt rateAt)
variable {o : N M} {G₀ : Real M → N M}

def pay (H : N M → Real M → N M → Fn M) (d n q p : N M) (r : Real M) :=
  stretch (weight (pad H) d n (plus n q) (idx q r)) (IU823FO.cut p (width (schedule H) d))

theorem payD (a : GridDef H) (n q p : N M) (d : Num C I) (r : RV C X) :
    Num C (fun z => pay H (I z) n q p (X z)) :=
  let h : GridDef (pad H) := pad_def a
  stretchD (weightD h d (Num.const _) (Num.const _) (Grid.digitD (list q) r))
    ((Num.const p).cut (((FnV.fixed (clock h).inside).call d).hi.lo))

theorem payM (a : GridDef H) (d n q p : N M) : Measured (pay H d n q p) :=
  fun r => payD a _ _ _ (Num.const _) r

theorem payW (d n q p : N M) : Window q (pay H d n q p) := by
  intro x y u
  rw [pay,pay,idx_eq _ u]

theorem pay_price (a : GridDef H) (d n q p : N M) :
    avg q (pay H d n q p) ≤
      FirstJump.Coding.Internal.rescale (pad H) n (plus n q) p d := by
  let f := weight (pad H) d n (plus n q)
  let j := IU823FO.cut p (width (schedule H) d)
  have b := weight_in (pad_def a) d n (plus n q)
  have r : Inside (fun i => pay H d n q p (point (list q) i)) := measured_in _ (payM a _ _ _ _)
  have v := sum_eq (n:=pow q) r (scale_in b j) (fun i h => by
    rw [pay,idx,point_id _ h])
  change accum _ _ ≤ _
  rw [v,sum_scale b]
  unfold FirstJump.Coding.Internal.rescale
  rw [←weight_sum (pad_def a)]
  exact stretch_mono _ (accum_grows b (scale_order 1 (leQ n q)))

theorem rawM (a : GridDef H) (d n q i : N M) (x r : Real M) :
    Measured (Signed.raw H d n q i x r) :=
  fun t => (a (Num.const n) (vdD (FnV.fixed (clock (pad_def a)).inside) (Num.const d)
    (RV.const x) ((RV.const r).join t)) (Num.const q)).call (Num.const i)

theorem rawW (a : GridDef H) (d n q i : N M) (x r : Real M) :
    Window (pos (schedule H) d) (Signed.raw H d n q i x r) := by
  intro t u b
  unfold Signed.raw
  rw [stage_local (s:=schedule H) (d:=d) (clock (pad_def a)) (x:=x) (y:=x) (fun _ _ => rfl)
    (join_local (s:=t) (t:=u) (x:=r) (y:=r) (fun _ _ => rfl) b)]

theorem extend_cond (a : Measured G) (w : Window k G) (h : k ≤ p) (l : N M) (x : Real M) :
    Energy.cond (list p) G l x =
      stretch (Energy.cond (list k) G l x) (IU823FO.cut p k) := by
  obtain ⟨t,e⟩ := apart h
  rw [e,Exit.cut_plus]
  exact avg_grow (G:=fun y => G (patch l x y))
    (fun y => a (patchD (Num.const _) (RV.const _) y))
    (fun _ _ u => w _ _ (patch_agree _ _ u)) _ x

end MartinLR.Time
