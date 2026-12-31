import Directed.PersistentSeparation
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

theorem late_thin {P : N M → Real M → Prop} (ad : AD M) (d : ChoiceDef M P)
    (q : ∃ l, ∀ i, l ≤ i → Thin (P i) (S k)) :
    Thin (fun x => ∃ l, ∀ i, l ≤ i → P i x) k := by
  let U := fun l x => ∀ i, l ≤ i → P i x
  have y : ChoiceDef M U := by
    intro Γ A I X l x
    apply IU823FO.D.allN
    let i := Num.norm (V.last A)
    exact (l.up.le i).imp (d i x.up)
  have b : Shift.nested U := fun e _ a _ l => a _ (ll e l)
  obtain ⟨l,t⟩ := q
  exact FirstJump.Internal.Estimates.nested_price ad y b
    (fun i => (t (plus i l) (leQ _ _)).sub fun _ a => a _ (leP _ _))

theorem paired_ae (ad : AD M) (R₀ : Labels.Rows B k Φ D₀)
    (u : TagD τ) (h : Inside f) (s : Predictor.Fits f k (Predictor.signal Φ τ))
    (p : 0 < k) : AE (fun z => Tensor.Paired h k (fstTape z) (sndTape z)) := by
  intro e
  obtain ⟨d,a,v⟩ := independent_price ad R₀ u h s p (S (S e))
  let P := fun n x => ∃ l, ∀ j, l ≤ j → large h k d n j x
  have t : ChoiceDef M P := by
    intro Γ A _ _ n x
    apply IU823FO.D.exN
    apply IU823FO.D.allN
    let l := (Num.norm (V.last A)).up
    let j := Num.norm (V.last A.up)
    exact (l.le j).imp (largeD h k d n.up.up j x.up.up)
  have g (n) : Thin (P n) (S e) :=
    late_thin (P:=large h k d n) ad (fun j x => largeD h k d (Num.const n) j x) (v n)
  exact (late_thin (k:=e) ad t ⟨0,fun n _ => g n⟩).sub fun _ w => unmatched h a w

theorem pairedD (h : Inside f) (k : N M) (v : RV A x) (u : RV A y) :
    IU823FO.D A (fun z => Tensor.Paired h k (x z) (y z)) := by
  apply IU823FO.D.allN
  let i := Num.norm (V.last A)
  apply IU823FO.D.imp (i.lt (Num.const k))
  apply IU823FO.D.exN
  let t := Num.norm (V.last A.up)
  apply IU823FO.D.and (t.lt (Num.const k))
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  apply IU823FO.D.exN
  let r := (Num.norm (V.last A.up.up)).up.up.up
  let n := (Num.norm (V.last A.up.up.up)).up.up
  let l := (Num.norm (V.last A.up.up.up.up)).up
  let j := Num.norm (V.last A.up.up.up.up.up)
  exact (l.le j).and ((debitD h i.up.up.up.up.up t.up.up.up.up j n
    v.up.up.up.up.up.up u.up.up.up.up.up.up).le (timesD r (stretchD (Num.const _) n)))

theorem paired_rows (ad : AD M) (R₀ : Labels.Rows B k Φ D₀)
    (u : TagD τ) (h : Inside f) (s : Predictor.Fits f k (Predictor.signal Φ τ))
    (p : 0 < k) : AE (fun y => AE (fun x => Tensor.Paired h k x y)) := by
  have w := fubini_out true ad (P:=fun z => Tensor.Paired h k (fstTape z) (sndTape z))
    (fun x => pairedD h k (fstD x) (sndD x)) (paired_ae ad R₀ u h s p)
  change AE (fun y => AE (fun x => Tensor.Paired h k (fstTape (join x y)) (sndTape (join x y)))) at w
  simpa only [fst_join,snd_join] using w

end Tensor

end Directed
