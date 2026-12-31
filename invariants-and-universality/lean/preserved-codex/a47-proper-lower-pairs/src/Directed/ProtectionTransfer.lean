import Directed.JointPiThree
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

theorem local_choice (p : TLe P X) (c : TLe C X) (U : Real M) :
    ChoiceDef M (localException X P U C) := by
  have a := signal_stages (augment_scan p) (answer_scan X) (feeStage_stages c)
  intro Γ A _ _ i x
  apply (openR U 0 (fstD x)).neg.and
  apply IU823FO.D.allN
  apply IU823FO.D.exN
  exact CohenInternal.stageVarD a (i.up.up.cp (Num.norm (IU823FO.V.last A)).up)
    (Num.norm (IU823FO.V.last A.up)) x.up.up

def declines (X P R U C : Real M) (e : N M) (σ : Real M → Real M) (i : N M) (V : Real M) :=
  ∀ Y, Implements (join (join X (join P R)) V) e (bit Y) →
    protectedAt X σ (join R Y) → ¬localException X P U C i (join R Y)

theorem declinesD (p : TLe P X) (c : TLe C X) (s : MapD σ) (R U : Real M) (e : N M) :
    ChoiceDef M (declines X P R U C e σ) := by
  intro Γ A _ _ i x
  apply IU823FO.D.allR
  let y := RV.view (IU823FO.V.last A)
  let z := (RV.const R).join y
  exact (runD e ((RV.const (join X (join P R))).join x.up) y).imp
    ((protectedR s X z).imp (local_choice p c U i.up z).neg)

theorem transfer_protection (ad : AD M) (s : Sampler μ) (p : TLe P X)
    (c : TLe C X) (u : TLe U X) (a : ∀ R, ¬OpenAt U 0 R → priceAt μ R C)
    (h : feePC X (experiment μ)) (g : ¬OpenAt U 0 R) (w : _root_.Edge.Weak (jump X) R)
    (e : N M) : AE (fun V => ∀ Z, Implements (join (join X (join P R)) V) e (bit Z) →
      protectedAt X (experiment μ) (join R Z) → protectedAt (join X (join P R)) (μ R) Z) := by
  have t (i) : AE (declines X P R U C e (experiment μ) i) := by
    intro k
    apply (watched_section ad p w e (experimentD s) h (local_presented p c u i)
      (local_full ad s p c u a i) k).sub
    intro V z
    exact byContradiction fun q => z fun Y f y b => q ⟨Y,f,y,b⟩
  apply (all_fair ad (declinesD p c (experimentD s) R U e) t).mono
  intro V v Y f y
  have q := (all_local (W:=join R Y) P c (μ:=μ) (by rw [fst_join];exact a R g)).mpr
    (fun i m => v i Y f y ⟨by rw [fst_join];exact g,m⟩)
  simpa only [augmented,fst_join,snd_join] using q

end Game

end Observation

end Directed
