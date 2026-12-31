import Directed.NoForecast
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

namespace Binary
open Predictor Tensor RR.Internal.Reading
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ c₁ c₂ : N M}
variable {P₁ P₂ : Track M} {D₀ : Real M → Prop} {Φ : Real M → Real M}
variable {τ : N M → Real M → N M} {S₀ : N M → Real M → Real M}
open PrefixGap
variable {g : Fn M}

theorem hardTrialD (h : Inside f) (Y : Real M) (t : Num A p) (n : Num A q) :
    IU823FO.D A (fun z => hard (trial h (p z) Y) (q z)) := by
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  let l := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  let y := RV.const (A:=A.up.up) Y
  exact (l.le j).imp ((timesD (Num.const _) (wtD h t.up.up y j n.up.up)).le
    (timesD (Num.const _) (wtD h t.up.up y j n.up.up.s)))

theorem eventTrialD (h : Inside f) (Y : Real M) (r : N M) (t : Num A p) (n : Num A q) :
    IU823FO.D A (fun z => event (trial h (p z) Y) r (q z)) :=
  (((FnV.fixed (residuePC (o:=Null M) ident).1).call n.s).eq (Num.const _)).and
    ((hardTrialD h Y t n.s).and (hardTrialD h Y t n.s.s).neg)

theorem stopsD (h : Inside f) (Y : Real M) (r : N M) (t : Num A p) :
    IU823FO.D A (fun z => stops (trial h (p z) Y) r) := by
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  let l := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact (l.le j).imp (eventTrialD h Y r t.up.up j).neg

theorem forecastD (h : Inside f) (Y : Real M) (r : N M)
    (s : Num A p) (t : Num A q) (u : RV A x) :
    IU823FO.D A (fun z => forecast (trial h (p z) Y) (trial h (q z) Y) r (x z)) := by
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  let l := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact (l.le j).imp ((eventTrialD h Y r s.up.up j).imp
    (((bitD u.up.up j).eq (Num.const _)).iff (hardTrialD h Y t.up.up j.s).neg))

theorem stops_all (ad : AD M) (h : Inside f) (Y : Real M) (r : N M) :
    AE (fun x => ∀ i t, forecast (trial h i Y) (trial h t Y) r x → stops (trial h i Y) r) := by
  apply all_fair ad
  · intro Γ A _ _ i x
    apply IU823FO.D.allN
    exact (forecastD h Y r i.up (Num.norm (V.last A)) x.up).imp (stopsD h Y r i.up)
  intro i
  exact all_fair ad (fun t x => (forecastD h Y r (Num.const i) t x).imp
    (stopsD h Y r (Num.const _))) (fun t => no_forecast ad _ _ _)

end Binary

end Directed
