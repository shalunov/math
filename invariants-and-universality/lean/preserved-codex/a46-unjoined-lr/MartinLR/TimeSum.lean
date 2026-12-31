import MartinLR.TimeScore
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

def depthAt (f : Fn M) (L q l : N M) := plus (pos f L) (plus (pos f L) (plus q l))
def chargeSum (H : N M → Real M → N M → Fn M) (n q p l a L : N M) (m : Real M) :=
  accum (fromIndex (bill H n q p l m) a) L

theorem depth_at (z : Clock f) (c : d ≤ L) (q l : N M) :
    depth f d q ≤ ev (depthAt f L q l) := by
  have r : plus (ev (pos f d)) q ≤ depthAt f L q l := by
    unfold depthAt
    rw [←add_assoc]
    have t := position_le z c
    exact sum_mono (sum_mono t t) (leP ..)
  exact sum_mono r r

theorem billD (a : GridDef H) (n q p l : N M) (m : RV C X) (d : Num C I) :
    Num C (fun z => bill H n q p l (X z) (I z)) := by
  refine stretchD (avgD (C:=C) (span p) (T:=fun z => basket H (I z) n q p (X z)) ?_) (Num.const _)
  exact payD a n q p d.up (m.up.join (seedD (pointD (list (span p)) (Num.norm (V.last C)))))

theorem bill_in (a : GridDef H) (n q p l : N M) (m : Real M) :
    Inside (bill H n q p l m) :=
  graph_exists (billD a n q p l (RV.const m) (Num.norm (V.root M)))

theorem score_in (h : Data F v₀ E i u β Δ) (e n l g q p : N M) (x m r : Real M) :
    Inside (score Δ e n l g q p x m r) := by
  have a : Clock (schedule (orderGrid Δ)) := clock (pad_def (order_def h))
  apply graph_exists
  let d := Num.norm (V.root M)
  refine stretchD (avgD (C:=base M) (span p)
    (T:=fun z y => frozen Δ (schedule (orderGrid Δ)) x m e n (asN M z) q q g (patch l r y)) ?_)
    (Num.const _)
  exact Tables.frozen_var h a (RV.const x) (RV.const m) (Num.const e) (Num.const n)
    d.up (Num.const q) (Num.const g)
    (patchD (Num.const l) (RV.const r) (pointD (list (span p)) (Num.norm (V.last (base M)))))

theorem part_sum {T J : Fn M} (t : Inside T) (b : Inside J)
    (v : a ≤ d) (z : d ≤ d') (s : d' ≤ L)
    (e : ∀ j, d ≤ j → S j ≤ L → distance (T (S j)) (T j) ≤ J j) :
    distance (T d') (T d) ≤ accum (fromIndex J a) L := by
  obtain ⟨k,y⟩ := apart z
  let U := fromIndex J a
  have w := tail_in b a
  have r : ∀ i, i < k → distance (T (plus d (S i))) (T (plus d i)) ≤ U (plus d i) := by
    intro i h
    have f := leP d i
    unfold U fromIndex
    rw [ps,ite_eq_right (nlt (ll v f))]
    apply e _ f
    rw [←ps]
    exact ll (monoR d (Sle.mpr h)) (y ▸ s)
  have q := sum_chain (offset_in t d) (offset_in w d) r
  rw [p0,←y] at q
  apply ll _ (accum_grows w s)
  rw [y,offset_sum w]
  rw [y] at q
  exact ll q (leQ ..)

theorem scores (h : Data F v₀ E i u β Δ) (b : Ordering n g) (v : l ≤ a)
    (c : a ≤ d) (z : d ≤ d') (s : d' ≤ L) (e q : N M) (x m r : Real M) :
    let H := orderGrid Δ
    let p := depthAt (schedule H) L q l
    let T := score Δ e n l g q p x m r
    distance (T d') (T d) ≤ chargeSum H (line e n g) q p l a L m := by
  let f := schedule (orderGrid Δ)
  have o : Clock f := clock (pad_def (order_def h))
  apply part_sum (score_in h _ _ _ _ _ _ x m r) (bill_in (order_def h) _ _ _ _ m) c z s
  exact fun j u t => score_step h b (ll (ll v c) u) (depth_at o t q l) e x m r

end MartinLR.Time
