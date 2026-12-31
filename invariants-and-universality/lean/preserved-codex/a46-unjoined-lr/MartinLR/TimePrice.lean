import MartinLR.TimeIntegral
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


theorem charge_bound (h : GridDef H) (b : q ≤ p)
    (u : p = plus (pos (schedule H) L) k) (n l a : N M) :
    avg (ev p) (chargeSum H n q p l a L) ≤
      stretch (tailCost (pad H) n a L (plus n q)) (extra q p l k) := by
  let U := fun i => fromIndex (bill H n q p l (atm (ev p) i)) a
  let W := fromIndex (FirstJump.Coding.Internal.rescale (pad H) n (plus n q)
    (pos (schedule H) L)) a
  have t : Matrix M U := fun i d => Num.cond (d.lt (Num.const a)) (Num.const 0)
    (billD h _ _ _ _ (pointD (list (ev p)) i) d)
  have z : Matrix M (fun d i => U i d) := fun d i => t i d
  have v : Inside W := tail_in (rescale_in (pad_def h) _ _ _) _
  change accum (fun i => accum (U i) L) (pow (ev p)) ≤ stretch (accum W L) _
  rw [exchange t,←sum_scale v]
  apply FirstJump.Coding.Internal.sum_le (partial_in z _) (scale_in v _)
  intro d w
  by_cases e : d < a
  · simp only [U,W,fromIndex,ite_eq_left e,zero_stretch]
    rw [sum_const,zero_stretch]
    exact refl _
  simp only [U,W,fromIndex,ite_eq_right e]
  exact bill_bound h b u w _ _

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩

theorem budget_num {y z t : N M} (v : q ≤ span p) (u : p = plus z k)
    (w : stretch y (S (plus t l)) ≤ ev (stretch (FirstJump.Coding.Internal.mass q) z)) :
    stretch (stretch y (extra q p l k)) t ≤ stretch (pow (units q p)) (ev p) := by
  have t₀ : stretch y (plus t l) ≤ stretch (FirstJump.Coding.Internal.mass q) z := by
    apply cancel_stretch (n:=S 0)
    rw [stretch_s,stretch_zero,stretch_s,stretch_zero]
    rwa [stretch_s] at w
  let r := IU823FO.cut (span p) q
  have a : plus q r = span p := by
    obtain ⟨j,b⟩ := apart v
    unfold r; rw [b,Exit.cut_plus]
  have e : plus (extra q p l k) t = plus (plus t l) (plus k (plus r (ev p))) := by
    unfold extra r
    ac_rfl
  have s : plus (plus (plus q q) z) (plus k (plus r (ev p))) =
      plus (units q p) (ev p) := by
    unfold units
    calc
      _ = plus (plus (plus q (plus q r)) (plus z k)) (ev p) := by ac_rfl
      _ = _ := by rw [a,←u]
  rw [←stretch_assoc,e,stretch_assoc]
  apply ll (stretch_mono _ t₀)
  change stretch (stretch (stretch (stretch 1 q) q) z) _ ≤ _
  rw [←stretch_assoc,←stretch_assoc,←stretch_assoc,←add_assoc q q,←add_assoc (plus q q) z,s,stretch_assoc 1 (units q p)]
  exact refl _

end MartinLR.Time
