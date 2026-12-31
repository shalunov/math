import MartinLR.TimeCross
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


def Closeness (Δ : Real M → Real M) (f : Fn M) (e n l g t : N M) (m : Real M)
    (d q d' q' : N M) :=
  ∀ x r, Cross (Tables.entry Δ f x m e n d' q' l r g) (rateAt f d' q' l)
    (Tables.entry Δ f x m e n d q l r g) (rateAt f d q l) t

def Bad (Δ : Real M → Real M) (f : Fn M) (e n l g t a L q : N M) (m : Real M) :=
  ∃ d d', a ≤ d ∧ d ≤ d' ∧ d' ≤ L ∧ ¬Closeness Δ f e n l g t m d q d' q

theorem badD (h : Data F v₀ E i u β Δ) (z : Clock f) (e n l g t a : N M) :
    Def2 M (Bad Δ f e n l g t a) := by
  intro Γ C I J X b q m
  apply D.exN; apply D.exN
  let d := (Num.norm (V.last C)).up
  let d' := Num.norm (V.last C.up)
  apply D.and ((Num.const _).le d)
  apply D.and (d.le d')
  apply D.and (d'.le b.up.up)
  apply D.neg
  apply allR; apply allR
  let x := (RV.view (V.last C.up.up)).up
  let r := RV.view (V.last C.up.up.up)
  let p := (q.up.up.add (Tables.sizeD z d' q.up.up (Num.const l))).up.up
  let v := (q.up.up.add (Tables.sizeD z d q.up.up (Num.const l))).up.up
  let A := stretchD (Tables.entryD h z x m.up.up.up.up (Num.const e) (Num.const n)
    d'.up.up q.up.up.up.up (Num.const l) r (Num.const g)) v
  let B := stretchD (Tables.entryD h z x m.up.up.up.up (Num.const e) (Num.const n)
    d.up.up q.up.up.up.up (Num.const l) r (Num.const g)) p
  exact (stretchD (absD A B) (Num.const t)).le (powerD (p.add v))

theorem bad_charge (h : Data F v₀ E i u β Δ) (b : Ordering n g)
    (v : l ≤ a) (y : Bad Δ (schedule (orderGrid Δ)) e n l g k a L q m) :
    let H := orderGrid Δ
    let p := depthAt (schedule H) L q l
    pow (units q p) < stretch (chargeSum H (line e n g) q p l a L m) k := by
  obtain ⟨d,d',c,z,s,r⟩ := y
  apply (total _ _).resolve_left
  intro j
  apply r
  intro x t
  obtain ⟨o,O,Y⟩ := score_units h (ll z s) e n l g q x m t
  obtain ⟨p,P,V⟩ := score_units h s e n l g q x m t
  have u := ll (stretch_mono k (scores h b v c z s e q x m t)) j
  rw [Y,V] at u
  exact normalize P O u

def start (a t j l : N M) := plus (S (plus (plus t j) l)) (ev a)

theorem thin_grid (h : Data F v₀ E i u β Δ) (b : Ordering n g)
    (z : Majorant (pad (orderGrid Δ))) (e l t j L : N M) :
    Later (fun q => Thin (Bad Δ (schedule (orderGrid Δ)) e n l g t
      (start (line e n g) t j l) L q) j) := by
  let a := line e n g
  let D := start a t j l
  let H := orderGrid Δ
  let f := schedule H
  have v : GridDef H := order_def h
  have u : l ≤ D := ll (leQ ..) (ll (le_of_lt (next _)) (leP ..))
  let W := plus L (S D)
  have y : D < W := tll (next D) (leQ ..)
  apply (Signed.tail_bound (m:=W) z a (S (plus (plus t j) l)) y).map
  intro q w
  let p := depthAt f W q l
  have r : q ≤ p := ll (leP ..) (ll (leQ ..) (leQ ..))
  have k : p = plus (pos f W) (plus (pos f W) (plus q l)) := rfl
  apply (window_markov (p:=t) (q:=units q p) (j:=j) (chargeM v a q p l D W)
    (chargeW H r _ _ _ _) (ll (stretch_mono _ (charge_bound v r k _ _ _))
    (budget_num (ll r (ll (leP ..) (leP ..))) k w))).sub
  rintro m ⟨d,d',c,z',s',r'⟩
  exact bad_charge h b u (e:=e) (L:=W) (q:=q) ⟨d,d',c,z',ll s' (leP ..),r'⟩

def Repeats (Δ : Real M → Real M) (f : Fn M) (e n l g t : N M) (m : Real M) :=
  ∃ a, ∀ d, a ≤ d → ∀ d', d ≤ d' →
    ∀ k, ∃ q, k ≤ q ∧ Closeness Δ f e n l g t m d q d' q

theorem temporal (ad : AD M) (h : Data F v₀ E i u β Δ) (b : Ordering n g) (e l t : N M) :
    AE (Repeats Δ (schedule (orderGrid Δ)) e n l g t) := by
  have z := order_majorant ad h
  have w : Clock (schedule (orderGrid Δ)) := clock z.internal
  intro j
  let a := start (line e n g) t (S j) l
  have c := recurrent_price (j:=j) ad (badD h w e n l g t a)
    (fun _ _ y _ _ ⟨d,d',s,q,v,r⟩ => ⟨d,d',s,q,ll v y,r⟩)
    (thin_grid h b z e l t (S j))
  apply c.sub
  intro m p
  apply Classical.byContradiction
  intro v
  apply p
  refine ⟨a,fun d u d' t' k => ?_⟩
  apply Classical.byContradiction
  intro r
  exact v ⟨d',k,fun q j => ⟨d,d',u,t',refl _,fun y => r ⟨q,j,y⟩⟩⟩

end MartinLR.Time
