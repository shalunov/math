import MartinLR.Wider
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Rates
open Classical Computes
open FirstJump.Coding.Internal (v vd vD vdD Clock pos limit_local agree_limit clock)
open FirstJump.Majorants.Internal
open FirstJump.Internal.Shifted (tables join_window)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution Hyp MartinLR.Signed
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M} {a b d e i j n q g w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f : Fn M} {K₀ : Real M} {v₀ : Full K₀} {J₀ : Weighted.Catalog x}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open Weighted (Process Ordering outcome leafOrder projected scaledHist)
variable {A B : N M} {c : Coins A} {b₀ : Coins B} {G : Real M → N M} {H : Process M}
open Weighted (aligned keyAt Catalog dataRow)
open FirstJump.Coding.Internal (wordsD stage_local)
variable {I₁ I₂ I₃ I₄ I₅ : Γ → N M}
open FirstJump.Minima.Internal (accessSelf)
open Rounding (distance)
open MartinLR.Tables MartinLR.Recovery.Hidden
open FirstJump.Internal.Shifted (AE)
open RR.Internal.Reading
variable {d' k' L : N M} {T R : Fn M} {I₆ I₇ : Γ → N M}

variable {I₈ I₉ : Γ → N M}

/-- Normalized difference of the conditional means for a single
ordering. Neither auxiliary grid width nor denominator alignment occurs. -/
def Difference (Δ : Real M → Real M) (f : Fn M) (e : N M) (m : Real M)
    (n l g d k d' k' : N M) :=
  let p := rateAt f d' k' l
  let q := rateAt f d k l
  ∀ x r, stretch (distance
    (stretch (entry Δ f x m e n d' k' l r g) q)
    (stretch (entry Δ f x m e n d k l r g) p)) (loss n) ≤ pow (plus p q)

def Fine (Δ : Real M → Real M) (f : Fn M) (e : N M) (m : Real M)
    (n l g d k d' z : N M) :=
  ∀ k', z ≤ k' → Difference Δ f e m n l g d k d' k'

def FromGrid (Δ : Real M → Real M) (f : Fn M) (e : N M) (m : Real M)
    (n l g d q : N M) :=
  ∀ k, q ≤ k → ∀ d', d ≤ d' → ∃ z, Fine Δ f e m n l g d k d' z

def FromStage (Δ : Real M → Real M) (f : Fn M) (e : N M) (m : Real M)
    (n l g t : N M) :=
  ∀ d, t ≤ d → ∃ q, FromGrid Δ f e m n l g d q

def Steady (Δ : Real M → Real M) (f : Fn M) (e n l g : N M) (m : Real M) :=
  ∃ t, FromStage Δ f e m n l g t

theorem differenceD (h : Data F v₀ E i u β Δ) (a : Clock f) (e n l : N M)
    (m : RV C X) (g : Num C I) (d : Num C I₁) (k : Num C I₂) (d' : Num C I₃) (k' : Num C I₄) :
    D C (fun z => Difference Δ f e (X z) n l (I z) (I₁ z) (I₂ z) (I₃ z) (I₄ z)) := by
  apply allR; apply allR
  let x := (RV.view (V.last C)).up
  let r := RV.view (V.last C.up)
  let p := (k'.add (sizeD a d' k' (Num.const l))).up.up
  let q := (k.add (sizeD a d k (Num.const l))).up.up
  let A := stretchD (entryD h a x m.up.up (Num.const e) (Num.const n) d'.up.up k'.up.up
    (Num.const l) r g.up.up) q
  let B := stretchD (entryD h a x m.up.up (Num.const e) (Num.const n) d.up.up k.up.up
    (Num.const l) r g.up.up) p
  exact (stretchD ((A.cut B).add (B.cut A)) (Num.const (loss n))).le
    (stretchD (Num.const 1) (p.add q))

theorem fineD (h : Data F v₀ E i u β Δ) (a : Clock f) (e n l : N M)
    (m : RV C X) (g : Num C I) (d : Num C I₁) (k : Num C I₂) (d' : Num C I₃) (v : Num C I₄) :
    D C (fun z => Fine Δ f e (X z) n l (I z) (I₁ z) (I₂ z) (I₃ z) (I₄ z)) := by
  apply D.allN
  let k' := Num.norm (V.last C)
  exact (v.up.le k').imp (differenceD h a e n l m.up g.up d.up k.up d'.up k')

theorem fromGridD (h : Data F v₀ E i u β Δ) (a : Clock f) (e n l : N M)
    (m : RV C X) (g : Num C I) (d : Num C I₁) (q : Num C I₂) :
    D C (fun z => FromGrid Δ f e (X z) n l (I z) (I₁ z) (I₂ z)) := by
  apply D.allN
  let k := Num.norm (V.last C)
  apply D.imp (q.up.le k)
  apply D.allN
  let d' := Num.norm (V.last C.up)
  apply D.imp (d.up.up.le d')
  apply D.exN
  exact fineD h a e n l m.up.up.up g.up.up.up d.up.up.up k.up.up d'.up (Num.norm (V.last C.up.up))

theorem fromStageD (h : Data F v₀ E i u β Δ) (a : Clock f) (e n l : N M)
    (m : RV C X) (g : Num C I) (v : Num C I₁) :
    D C (fun z => FromStage Δ f e (X z) n l (I z) (I₁ z)) := by
  apply D.allN
  let d := Num.norm (V.last C)
  apply D.imp (v.up.le d)
  apply D.exN
  exact fromGridD h a e n l m.up.up g.up.up d.up (Num.norm (V.last C.up))

theorem steadyD (h : Data F v₀ E i u β Δ) (a : Clock f) (e n l : N M)
    (g : Num C I) (m : RV C X) : D C (fun z => Steady Δ f e n l (I z) (X z)) := by
  apply D.exN
  exact fromStageD h a e n l m.up g.up (Num.norm (V.last C))

end MartinLR.Rates
