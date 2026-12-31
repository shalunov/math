import Directed.ProfileForecast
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
variable {T₀ : N M → Real M → Real M}
open RR.Internal.Consumer Labels MaskRead

theorem observed_change (ad : AD M) (a : FamilyD M S₀) (b : FamilyD M T₀)
    (h : Inside f) (o : Inside g) (u : Predictor.Fits f k S₀) (v : Predictor.Fits g k T₀) :
    AE (fun x => ∀ i t, i < k → t < k → degree (S₀ i x) = degree (T₀ t x) →
      LimitedBill (actualTrack h i (S₀ i x) x) (actualTrack o t (T₀ t x) x)) := by
  let P := fun i t x => i < k → t < k → degree (S₀ i x) = degree (T₀ t x) →
    LimitedBill (actualTrack h i (S₀ i x) x) (actualTrack o t (T₀ t x) x)
  have d : Requests M P := fun i t x =>
    (i.lt (Num.const k)).imp ((t.lt (Num.const k)).imp
      (((V.degree (a i x)).eq (V.degree (b t x))).imp
        (actualBillD h o i t (a i x) (b t x) x x)))
  have q (i t) : AE (P i t) := by
    by_cases z : i < k ∧ t < k
    · let A := raw_row h u z.1
      let B := raw_row o v z.2
      have y : MapD (S₀ i) := fun x => a (Num.const _) x
      have w : MapD (T₀ t) := fun x => b (Num.const _) x
      apply (degree_change ad y w A B (fun _ => leP _ _) (fun _ => leP _ _)).mono
      exact fun _ e _ _ l => realized_change A B (fun _ => leP _ _) (fun _ => leP _ _) (e l)
    exact certain fun _ c w => (z ⟨c,w⟩).elim
  apply all_fair ad
  · intro Γ A _ _ i x
    apply IU823FO.D.allN
    exact d i.up (Num.norm (V.last A)) x.up
  intro i
  exact all_fair ad (fun t x => d (Num.const i) t x) (q i)

theorem mixed_trial (h : Inside f) (o : Inside g)
    (v : viewAt f j i X = Cyl Y j) (u : viewAt g j t X = Cyl W j) (l : n ≤ j) :
    totalBill (trial h i X) (trial o t X) j j n =
      totalBill (actualTrack h i Y X) (actualTrack o t W X) j j n := by
  apply sigma_eq (bill_in _ _ _ _ _) (bill_in _ _ _ _ _)
  intro m a
  have q := le_of_lt (tll a l)
  have b := Sle.mpr (tll a l)
  simp only [Predictor.bill,Tensor.trial,actualTrack,wt_actual v q,wt_actual v b,wt_actual u q,wt_actual u b]

theorem table_transport (ad : AD M) (a : FamilyD M S₀) (b : FamilyD M T₀)
    (h : Inside f) (o : Inside g) (u : Predictor.Fits f k S₀) (v : Predictor.Fits g k T₀) :
    AE (fun x => ∀ i t, i < k → t < k → degree (S₀ i x) = degree (T₀ t x) →
      LimitedBill (trial h i x) (trial o t x)) := by
  apply ((observed_change ad a b h o u v).both
    ((fits_eventually ad a h u).both (fits_eventually ad b o v))).mono
  rintro x ⟨w,⟨p,c⟩,⟨q,d⟩⟩ i t l r z
  obtain ⟨s,y⟩ := w i t l r z
  refine ⟨s,fun n => ?_⟩
  obtain ⟨m,e⟩ := y n
  refine ⟨plus (plus p q) (plus m n),fun j J => ?_⟩
  have g := ll (leP _ _) J
  have f := ll (leQ _ _) J
  rw [mixed_trial h o (c j (ll (leP _ _) g) i l) (d j (ll (leQ _ _) g) t r) (ll (leQ _ _) f)]
  exact e j (ll (leP _ _) f)

end Binary

end Directed
