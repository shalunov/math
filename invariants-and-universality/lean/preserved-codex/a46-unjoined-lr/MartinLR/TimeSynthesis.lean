import MartinLR.TimeBad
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
open MartinLR.Tables (sizeAt rateAt)
open MartinLR.Tables (entry)
variable {o : N M} {G₀ : Real M → N M}
open Signed (frozen depth order_def order_majorant)
open Weighted (Ordering)
open MartinLR.Recovery.Signed (offset_in offset_sum)

variable {a₁ a₂ b₁ b₂ t₁ t₂ f₁ f₂ : N M}
open MartinLR.Steady (FixedStage SpatialStatement)

theorem fixedD (h : Data F v₀ E i u β Δ) (a : Clock f)
    (e n l g p : N M) (d : Num C I) (m : RV C X) :
    D C (fun z => FixedStage Δ f e n l g (I z) p (X z)) := by
  apply D.exN; apply D.allN
  let q := Num.norm (V.last C)
  let k := Num.norm (V.last C.up)
  apply D.imp (q.up.le k)
  apply D.allN
  let t := Num.norm (V.last C.up.up)
  apply D.imp (q.up.up.le t)
  apply allR; apply allR
  let x := (RV.view (V.last C.up.up.up)).up
  let r := RV.view (V.last C.up.up.up.up)
  let d' := d.up.up.up
  let y := (t.add (Tables.sizeD a d' t (Num.const l))).up.up
  let v := (k.up.add (Tables.sizeD a d' k.up (Num.const l))).up.up
  let A := stretchD (Tables.entryD h a x m.up.up.up.up.up (Num.const e) (Num.const n)
    d'.up.up t.up.up (Num.const l) r (Num.const g)) v
  let B := stretchD (Tables.entryD h a x m.up.up.up.up.up (Num.const e) (Num.const n)
    d'.up.up k.up.up.up (Num.const l) r (Num.const g)) y
  exact (stretchD (absD A B) (Num.const p)).le (powerD (y.add v))

theorem assemble (v : Repeats Δ f e n l g (S (S (loss n))) m)
    (z : ∀ d, FixedStage Δ f e n l g d (S (S (loss n))) m) :
    Rates.Steady Δ f e n l g m := by
  obtain ⟨a,y⟩ := v
  refine ⟨a,fun d h => ?_⟩
  obtain ⟨q,s⟩ := z d
  refine ⟨q,fun k u d' w => ?_⟩
  obtain ⟨q',t⟩ := z d'
  obtain ⟨p,b,r⟩ := y d h d' w (plus q q')
  refine ⟨q',fun k' B x v => ?_⟩
  have L : Closeness Δ f e n l g (S (S (loss n))) m d k d p :=
    s k u p (ll (leP ..) b)
  have R : Closeness Δ f e n l g (S (S (loss n))) m d' p d' k' :=
    t p (ll (leQ ..) b) k' B
  have C := cross_triangle (r x v) (L x v)
  have J := R x v
  unfold Cross at J
  exact cross_triangle (ll (scale_order _ (le_of_lt (next _))) J) C

theorem steady_of_spatial (ad : AD M) (h : Data F v₀ E i u β Δ)
    (b : Ordering n g) (e l : N M)
    (s : ∀ d, AE (FixedStage Δ (schedule (orderGrid Δ)) e n l g d (S (S (loss n))))) :
    AE (Rates.Steady Δ (schedule (orderGrid Δ)) e n l g) := by
  have a : Clock (schedule (orderGrid Δ)) := clock (pad_def (order_def h))
  have w := ae_all ad (F:=fun d => FixedStage Δ (schedule (orderGrid Δ)) e n l g d (S (S (loss n))))
    (fun d m => fixedD h a _ _ _ _ _ d m) s
  exact ((temporal ad h b e l (S (S (loss n)))).both w).mono fun _ p => assemble p.1 p.2

end MartinLR.Time
