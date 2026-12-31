import Directed.ProtectionCost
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

def challenge (X : Real M) (f : Fn M) (n : N M) := cp (bit X (pred n)) (f (pred n))

theorem challenge_le (a : Computes (bit X) f) : Computes (bit X) (challenge X f) :=
  ((Computes.self (bitIn X)).ap ident.prev).pair (a.ap ident.prev)

theorem challenge_bits (X : Real M) (f : Fn M) : responseBits (challenge X f) = bit X :=
  funext fun i => by simp only [responseBits,challenge,lo_cp,pred_s]

theorem challenge_ban (X : Real M) (f : Fn M) : ban (challenge X f) = f :=
  funext fun i => by simp only [ban,challenge,hi_cp,pred_s]

/-- One cone works for every presented test, on every name. -/
theorem protection (ad : AD M) (u : MapD σ) (q : AC (idealFull F) (law σ))
    (r : regular F) :
    OnCone (fun X => ∀ f, Computes (bit X) f → priced σ f → F X (rejects f)) := by
  rcases determine ad (payoffD r.1 u) with ⟨s,h,w⟩|⟨s,h,w⟩
  · exact (no_block ad u q r h w).elim
  refine ⟨code s,fun X l f a p => ?_⟩
  let b := challenge X f
  let c := runII s b
  have v := challenge_le a
  have x := escape_degree (codeRead h l) v (challenge_bits X f)
  have e := w _ _ v.1 (runII_in h v.1) (playsII h v.1)
  unfold payoff at e
  rw [challenge_ban] at e
  exact (r.2.1 _ _ x _ (rejectsR a.1)).mp (byContradiction fun t => e ⟨p,t⟩)

end Observation

end Directed
