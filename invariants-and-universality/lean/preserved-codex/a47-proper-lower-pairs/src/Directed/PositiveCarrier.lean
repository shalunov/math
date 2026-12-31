import Directed.ObservationReceiver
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

/-- Restriction to a positive carrier can be represented by the law
of a total sampler. It suffices that the sampler is nonsingular there. -/
theorem positive_carrier (ad : AD M) (s : MapD σ) (r : Region M E) (h : carrier σ D₀ E)
    (v : Positive (fun x => E (σ x))) :
    ∃ τ, MapD τ ∧ AC (law τ) D₀ := by
  let A₀ := fun x => E (σ x)
  have a : Region M A₀ := fun x => r (s x)
  refine ⟨fun x => σ (route A₀ x),fun x => s (routeD a x),?_⟩
  intro B b c
  have p : Region M (fun x => E (σ x) → B (σ x)) := fun x => (r (s x)).imp (b (s x))
  exact AE.mono (AE.both (route_hits ad a v) (route_pull ad p (h.2 _ b c) A₀))
    fun _ z => z.2 z.1

/-- If every sampler fails, a single full event of the filter is null
for each specified sampler. This includes completed model events. -/
theorem singular_filter (ad : AD M) (dc : DC M) (a : classD D₀) (f : FilterLaw D₀)
    (u : ¬∃ τ, MapD τ ∧ AC (law τ) D₀) (s : MapD σ) :
    ∃ E, Region M E ∧ D₀ E ∧ law σ (fun y => ¬E y) := by
  obtain ⟨E,r,h⟩ := least_full ad dc s a f
  refine ⟨E,r,h.1,fun k => ?_⟩
  exact Thin.sub (not_not.mp (fun b => u (positive_carrier ad s r h ⟨k,b⟩)) :
    Thin (fun x => E (σ x)) k) fun _ p => not_not.mp p

end Observation

end Directed
