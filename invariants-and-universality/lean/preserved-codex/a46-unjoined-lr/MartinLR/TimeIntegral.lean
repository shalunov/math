import MartinLR.TimeSum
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
open Signed (frozen depth order_def order_majorant)
open Weighted (Ordering)
open MartinLR.Recovery.Signed (offset_in offset_sum)


theorem avg_basket (a : GridDef H) (b : q ≤ p) (d n : N M) (m : Real M) :
    avg (span p) (basket H d n q p m) =
      stretch (avg (ev p) (fun s => pay H d n q p (join m s))) (ev p) := by
  rw [show span p = ev (ev p) from rfl,weave (basketM a d n q p m) (basketW b d n m)]
  have y (x : Real M) : (fun s => basket H d n q p m (join x s)) =
      (fun s => pay H d n q p (join m s)) := by
    funext s
    rw [basket,seed_join]
  simp only [y]
  exact avg_const _ _

theorem bill_mean (a : GridDef H) (b : q ≤ p) (d n l : N M) :
    avg (ev p) (fun m => bill H n q p l m d) =
      stretch (avg (span p) (pay H d n q p)) (plus (ev p) l) := by
  have y : Measured (fun m => avg (ev p) (fun s => pay H d n q p (join m s))) := by
    intro Γ C X m
    refine avgD (C:=C) (ev p) (T:=fun z s => pay H d n q p (join (X z) s)) ?_
    exact payM a _ _ _ _ (m.up.join (pointD (list _) (Num.norm (V.last C))))
  have u : Window (ev (ev p)) (pay H d n q p) :=
    fun _ _ v => payW d n q p _ _ (v.mono (ll b (ll (leP ..) (leP ..))))
  unfold span
  rw [weave (payM a d n q p) u,←avg_scale y]
  apply congrArg (avg _)
  funext m
  rw [bill,avg_basket a b,stretch_assoc]

def extra (q p l t : N M) := plus t (plus (IU823FO.cut (span p) q) (plus (ev p) l))

theorem bill_bound (a : GridDef H) (b : q ≤ p)
    (u : p = plus (pos (schedule H) L) k) (w : d < L) (n l : N M) :
    avg (ev p) (fun m => bill H n q p l m d) ≤
      stretch (FirstJump.Coding.Internal.rescale (pad H) n (plus n q)
        (pos (schedule H) L) d) (extra q p l k) := by
  have t := pay_price a d n q p
  have s := width_bound (s:=schedule H) (clock (pad_def a)) w
  have y : IU823FO.cut p (width (schedule H) d) =
      plus (IU823FO.cut (pos (schedule H) L) (width (schedule H) d)) k := by
    obtain ⟨j,e⟩ := apart s
    rw [u,e,Exit.cut_plus,add_assoc,Exit.cut_plus]
  change _ ≤ stretch _ (IU823FO.cut p (width (schedule H) d)) at t
  rw [y,stretch_assoc] at t
  have h : q ≤ span p := ll b (ll (leP ..) (leP ..))
  obtain ⟨z,v⟩ := apart h
  have i := avg_grow (payM a d n q p) (payW d n q p) z (Listing.blank M)
  rw [←v] at i
  rw [bill_mean a b,i,extra,v,Exit.cut_plus,stretch_assoc _ k,stretch_assoc _ z]
  exact stretch_mono _ (stretch_mono _ t)

theorem chargeM (h : GridDef H) (n q p l a L : N M) :
    Measured (chargeSum H n q p l a L) := by
  intro Γ C X m
  apply sumD (F:=fun z => fromIndex (bill H n q p l (X z)) a) (Num.const L)
  let i := Num.norm (V.last C)
  exact Num.cond (i.lt (Num.const a)) (Num.const 0) (billD h n q p l m.up i)

theorem chargeW (H : N M → Real M → N M → Fn M) (b : q ≤ p) (n l a L : N M) :
    Window (ev p) (chargeSum H n q p l a L) := by
  intro x y v
  have u : bill H n q p l x = bill H n q p l y := by
    have f (d) : basket H d n q p x = basket H d n q p y := by
      funext t
      exact payW d n q p _ _ ((join_local (s:=seedPart t) (t:=seedPart t) v (fun _ _ => rfl)).mono
        (ll b (ll (leP ..) (leP ..))))
    funext d
    rw [bill,bill,f]
  rw [chargeSum,chargeSum,u]

end MartinLR.Time
