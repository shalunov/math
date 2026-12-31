import Directed.PriceEscape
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

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900
open LeastPredecessor.Internal IU8114.Finite FirstJump.Minima.Internal _root_.Edge
variable {T₀ : N M → N M → Real M → Prop}
variable {ρ : Real M → Real M → Prop}
variable {φ ψ : Real M → Real M}

theorem presented_region (d : Presented X E) : Region M E := by
  obtain ⟨D,a,h⟩ := d
  rw [← show lim D = E from funext fun _ => propext (h _)]
  exact limR a

theorem local_full (ad : AD M) (s : Sampler μ) (p : TLe P X) (c : TLe C X) (u : TLe U X)
    (h : ∀ R, ¬OpenAt U 0 R → priceAt μ R C) (i : N M) :
    law (experiment μ) (fun W => ¬localException X P U C i W) := by
  have d : Region M (localException X P U C i) := presented_region (local_presented p c u i)
  apply (experiment_iff ad s (fun w => (d w).neg)).mpr
  apply certain
  intro R
  apply (test_full ad (σ:=μ R) (fun z => s (RV.const _) z) (join X (join P R))).mono
  intro Z r b
  have w := h R (by simpa only [fst_join] using b.1)
  apply (all_local (W:=join R (μ R Z)) P c (by rwa [fst_join]) |>.mp ?_ i b.2)
  simpa only [augmented,fst_join,snd_join] using r

def staticFees (σ : Real M → Real M) (i : N M) (_ : N M) (_ : Real M) :=
  feeOK σ (lo i) (hi i)

theorem static_stages (h : feePC X σ) : Stages X (staticFees σ) :=
  ⟨fun _ _ _ _ _ g => g,fun _ _ _ _ _ g => g,Check.pre h ident.left⟩

def jointSignal (X : Real M) (σ : Real M → Real M) :=
  signalAt (staticFees σ) (fun _ => X) (fun x => x)

theorem jointSignal_stages (h : feePC X σ) : Stages X (jointSignal X σ) :=
  signal_stages
    ⟨(Scan.fixed (TLe.refl X)).1,fun _ _ _ _ => same _ _⟩
    ⟨(Scan.self X).1,fun _ _ _ z => z.mono (leP _ _)⟩ (static_stages h)

theorem jointSignal_iff (h : feePC X σ) (W : Real M) :
    protectedAt X σ W ↔ ∀ e, ¬lim (byIndex (jointSignal X σ) e) W := by
  apply signal_iff (φ:=fun _ => X) (ψ:=fun x => x) (static_stages h)
  intro i w
  simp only [staticFees,lo_cp,hi_cp]
  exact ⟨fun a => ⟨0,a⟩,fun ⟨_,a⟩ => a⟩

end Game

end Observation

end Directed
