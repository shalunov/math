import Directed.TrialResponsive
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Tensor
open Predictor Product.PrimeRow
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 770000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ : N M}
open FirstJump.Internal.Estimates (Matrix singleton_sum)
open PrefixGap
variable {P₁ P₂ : Track M}

open Energy
variable {C₀ : Coins m}
open RR.Internal.Reading
variable {D₀ : Real M → Prop} {Φ : Real M → Real M} {τ : N M → Real M → N M}
variable {T₁ T₂ : Mirror M} {S₀ : N M → Real M → Real M}

def steep (h : Inside f) (k d b n j : N M) (x y : Real M) :=
  k*k*(2*density f d j n) < pow b*energy h k d j n x y

def large (h : Inside f) (k d n j : N M) (z : Real M) :=
  density f d j n ≤ 4*energy h k d j n (fstTape z) (sndTape z)

theorem densityD (d : N M) (h : Inside f) (j : Num A p) (n : Num A q) :
    Num A (fun z => density f d (p z) (q z)) :=
  let u := stretchD (Num.const 1) (spanD h j)
  let v := factD (timesD (Num.const 2) (timesD (Num.const (d*d)) (timesD u u)))
  volumeD (timesD v v) n

theorem rowVectorD {r : Γ → N M} (h : Inside f) (d : N M) (i : Num A r) (j : Num A p)
    (n : Num A q) (v : RV A x) : Num A (fun z => tableVec h d (p z) (q z) (x z) (r z)) := by
  let l := Num.norm (V.last A)
  let u := stretchD (Num.const 1) (spanD h j)
  let b := factD (timesD (Num.const 2) (timesD (Num.const (d*d)) (timesD u u)))
  let g := l.up
  let t := Num.norm (V.last A.up)
  let α := wtD h i.up.up v.up.up j.up.up g.s
  let β := wtD h i.up.up v.up.up j.up.up g
  apply Num.iter (s:=fun z => stem d (key f d (p z)) ((trial h (r z) (x z)).num (p z))
    ((trial h (r z) (x z)).den (p z))) (Num.const _) n
  exact branchD (stretchD (Num.const _) g) (leftD (Num.const d) b.up.up α β)
    (rightD (Num.const d) b.up.up α β) t

theorem rollD (h : Inside f) (k d : N M) (j : Num A p)
    (n : Num A q) (v : RV A x) : Num A (fun z => roll h k d (p z) (q z) (x z)) :=
  let i := Num.norm (V.last A.up)
  let l := (Num.norm (V.last A)).up
  let w := stretchD (Num.const 1) n
  w.tab (r:=fun z l => sigma k (fun i => atRow (tableVec h d (p z) (q z) (x z) i) l))
    (sigmaD (A:=A.up) (F:=fun z i => atRow (tableVec h d (p z.1) (q z.1) (x z.1) i)
      (asN M z.2)) (Num.const k) ((rowVectorD h d i j.up.up n.up.up v.up.up).look l))

theorem energyD (h : Inside f) (k d : N M) (j : Num A p)
    (n : Num A q) (v : RV A x) (u : RV A y) :
    Num A (fun z => energy h k d (p z) (q z) (x z) (y z)) :=
  gapD (stretchD (Num.const 1) n) (rollD h k d j n v) (rollD h k d j n u)

theorem steepD (h : Inside f) (k d b n : N M) (T : Mirror M) :
    ChoiceDef M (fun j x => steep h k d b n j x (T.run x)) := fun j x =>
  (timesD (Num.const (k*k)) (timesD (Num.const 2) (densityD d h j (Num.const n)))).lt
    (timesD (Num.const _) (energyD h k d j (Num.const n) x (T.read x)))

theorem largeD (h : Inside f) (k d : N M) (n : Num A q) (j : Num A p) (v : RV A x) :
    IU823FO.D A (fun z => large h k d (q z) (p z) (x z)) :=
  (densityD d h j n).le (timesD (Num.const 4) (energyD h k d j n (fstD v) (sndD v)))

end Tensor

end Directed
