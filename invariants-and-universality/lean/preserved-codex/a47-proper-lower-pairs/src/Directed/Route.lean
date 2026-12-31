import Directed.ClopenDistance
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

def route (E : Real M → Prop) (x : Real M) :=
  toggle x (IU8114.sample (minim (fun i => E (toggle x (IU8114.sample i)))))

theorem routeD (d : Region M E) (r : RV A x) :
    RV A (fun z => route E (x z)) :=
  toggleD r (sampleD (minD (P:=fun z i => E (toggle (x z) (IU8114.sample i)))
    (d (toggleD r.up (sampleD (Num.norm (V.last A)))))))

theorem route_degree (E : Real M → Prop) (X : Real M) :
    degree (route E X) = degree X := by
  let i := minim (fun j => E (toggle X (IU8114.sample j)))
  apply (degree_eq _ _).mpr
  constructor
  · exact toggle_le (TLe.refl _) (samplePC (kon i) ident)
  have h : TLe (toggle (route E X) (IU8114.sample i)) (route E X) :=
    toggle_le (TLe.refl _) (samplePC (kon i) ident)
  change TLe (toggle (toggle X (IU8114.sample i)) (IU8114.sample i)) _ at h
  rwa [toggle_cancel] at h

theorem route_hits (ad : AD M) (d : Region M E) (u : Positive E) :
    AE (fun x => E (route E x)) := by
  apply (reaches ad d u).mono
  intro x v
  exact (min_spec (P:=fun i => E (toggle x (IU8114.sample i)))
    (fun i => d (toggleD (RV.const x) (sampleD i))) v).1

theorem route_pull (ad : AD M) (d : Region M E₁) (u : AE E₁) (E : Real M → Prop) :
    AE (fun x => E₁ (route E x)) := by
  let L₀ := fun i x => E₁ (toggle x (IU8114.sample i))
  have r : ChoiceDef M L₀ := fun i x => d (toggleD x (sampleD i))
  have t : ∀ i, AE (L₀ i) := fun i k => flip_thin (IU8114.sample i) (u k)
  exact (all_fair ad r t).mono fun x h => h _

end Observation

end Directed
