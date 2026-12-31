import MartinLR.ThroughRates
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Steady
open MartinLR.Rates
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

def FixedStage (Δ : Real M → Real M) (f : Fn M) (e n l g d p : N M) (m : Real M) :=
  ∃ q, ∀ k, q ≤ k → ∀ k', q ≤ k' → ∀ x r,
    stretch (distance
      (stretch (entry Δ f x m e n d k' l r g) (rateAt f d k l))
      (stretch (entry Δ f x m e n d k l r g) (rateAt f d k' l))) p ≤
      pow (plus (rateAt f d k' l) (rateAt f d k l))

def SpatialStatement (M : Model.{u}) :=
  ∀ {K₀ E : Real M} {v₀ : Full K₀} {F : Real M → M.obj}
    {β Δ u : Real M → Real M} {i : N M} {f : Fn M}, AD M →
    Data F v₀ E i u β Δ → Clock f → ∀ e n l g d p,
    AE (FixedStage Δ f e n l g d p)
end MartinLR.Steady
