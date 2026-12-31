import Directed.TrialCommit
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

def Correct (f : Fn M) (k : N M) (T : N M → Real M → Real M) (X : Real M) :=
  ∃ l, ∀ j, l ≤ j → ∀ i, i < k → viewAt f j i X = Cyl (T i X) j

theorem trial_change (h : Inside f) (x : Correct f k S₀ X) (y : Correct f k S₀ Y)
    (l : i < k) (s : t < k) (a : LimitedBill (actualTrack h i (S₀ i X) X)
      (actualTrack h t (S₀ t Y) Y)) :
    LimitedBill (trial h i X) (trial h t Y) := by
  obtain ⟨u,x⟩ := x
  obtain ⟨v,y⟩ := y
  obtain ⟨r,w⟩ := a
  refine ⟨r,fun n => ?_⟩
  obtain ⟨b,p⟩ := w n
  refine ⟨plus (plus u v) (plus b n),fun j q => ?_⟩
  have e := ll (leP _ _) q
  have g := ll (leQ _ _) q
  rw [trial_bill h (x j (ll (leP _ _) e) i l) (y j (ll (leQ _ _) e) t s) (ll (leQ _ _) g)]
  exact p j (ll (leP _ _) g)

theorem responsive (R₀ : Labels.Rows B k Φ D₀) (h : Inside f)
    (x : Correct f k (Predictor.signal Φ τ) X)
    (y : Correct f k (Predictor.signal Φ τ) (T₁.run X))
    (p : T₁ ∈ system M) (q : D₀ X) (t : Responsive D₀ Φ k τ h X) :
    ∃ r, arranged h k r X (T₁.run X) := by
  obtain ⟨v,m⟩ := t T₁ p
  obtain ⟨π,a,b,l⟩ := matching R₀ q v (system_equiv p B X)
  apply arrange h a b
  intro i z
  obtain ⟨j,s,_,w,c⟩ := m i z
  rw [w _ (b.1 i z) (l _ z)]
  exact trial_change h x y z s c

theorem ae_arranged (ad : AD M) (R₀ : Labels.Rows B k Φ D₀)
    (u : TagD τ) (h : Inside f) (s : Predictor.Fits f k (Predictor.signal Φ τ))
    (p : T₁ ∈ system M) : AE (fun x => ∃ r, arranged h k r x (T₁.run x)) := by
  have a : Reading.MapD Φ := fun x => R₀.field.graph x
  have v : AE (Correct f k (Predictor.signal Φ τ)) := fits_eventually ad (signalD a u) h s
  have q : AE (fun x => Correct f k (Predictor.signal Φ τ) (T₁.run x)) :=
    fun j => mirror_thin T₁ (v j)
  apply ((all_changes ad R₀ u h s).both (v.both q)).mono
  exact fun _ z => responsive R₀ h z.2.1 z.2.2 p z.1.1 z.1.2.2

end Tensor

end Directed
