import Directed.TrialCauchy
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

def Straight (h : Inside f) (k : N M) (Y : Real M) :=
  smooth h k Y ∧ AE (fun x => smooth h k x ∧ ∀ i, i < k →
    ∃ t, t < k ∧ Comparable (trial h i x) (trial h t Y))

theorem straightening (ad : AD M) (R₀ : Labels.Rows B k Φ D₀)
    (u : TagD τ) (h : Inside f) (s : Predictor.Fits f k (Predictor.signal Φ τ))
    (p : 0 < k) : AE (Straight h k) := by
  have a : MapD Φ := fun x => R₀.field.graph x
  have t := smooth_ae ad (signalD a u) h s
  apply (t.both (paired_rows ad R₀ u h s p)).mono
  rintro y ⟨q,b⟩
  refine ⟨q,(t.both b).mono ?_⟩
  rintro x ⟨v,w⟩
  refine ⟨v,fun i l => ?_⟩
  obtain ⟨j,e,d⟩ := w i l
  exact ⟨j,e,comparable_trial h v q l e d⟩

def profile (h : Inside f) (k : N M) (Y : Real M) (i : N M) (x : Real M) :=
  minim (fun t => t < k ∧ LimitedBill (trial h i x) (trial h t Y))

theorem billD (h : Inside f) (i : Num A p) (t : Num A q) (v : RV A x) (u : RV A y) :
    IU823FO.D A (fun z => LimitedBill (trial h (p z) (x z)) (trial h (q z) (y z))) := by
  apply IU823FO.D.exN
  exact promiseD h i.up t.up (Num.norm (V.last A)) v.up u.up

theorem profileD (h : Inside f) (k : N M) (Y : Real M) : TagD (profile h k Y) := by
  intro Γ A I X i x
  apply minD (P:=fun z t => t < k ∧ LimitedBill (trial h (I z) (X z)) (trial h t Y))
  let t := Num.norm (V.last A)
  exact (t.lt (Num.const _)).and (billD h i.up t x.up (RV.const Y))

theorem profile_min (h : Inside f)
    (a : ∃ t, t < k ∧ Comparable (trial h i X) (trial h t Y)) :
    profile h k Y i X < k ∧ Comparable (trial h i X) (trial h (profile h k Y i X) Y) := by
  have d : LocalPred M (fun t => t < k ∧ LimitedBill (trial h i X) (trial h t Y)) :=
    fun t => (t.lt (Num.const k)).and (billD h (Num.const i) t (RV.const X) (RV.const Y))
  obtain ⟨j,l,p⟩ := a
  have t := (min_spec (P:=fun t => t < k ∧ LimitedBill (trial h i X) (trial h t Y)) d ⟨j,l,p.2.2⟩).1
  exact ⟨t.1,trial_live h _ _,trial_live h _ _,t.2⟩

theorem fixed_profiles (ad : AD M) (R₀ : Labels.Rows B k Φ D₀)
    (u : TagD τ) (h : Inside f) (s : Predictor.Fits f k (Predictor.signal Φ τ))
    (p : 0 < k) :
    ∃ Y, smooth h k Y ∧ AE (fun x => smooth h k x ∧ ∀ i, i < k →
      profile h k Y i x < k ∧ Comparable (trial h i x) (trial h (profile h k Y i x) Y)) := by
  obtain ⟨Y,z,t⟩ := (straightening ad R₀ u h s p).exists_mem
  exact ⟨Y,z,t.mono fun _ r => ⟨r.1,fun i l => profile_min h (r.2 i l)⟩⟩

end Tensor

end Directed
