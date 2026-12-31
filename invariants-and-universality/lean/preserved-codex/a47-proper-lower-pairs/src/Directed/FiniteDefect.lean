import Directed.PrincipalJoin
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

theorem thin_ceiling (u : Thin E k) : Ceiling E (Dyad.unit k) := by
  obtain ⟨U,v,p⟩ := u
  obtain ⟨C,q⟩ := solo_open (openR U k) (openO U k)
  refine fun i => ⟨C,fun x a => (q x).mpr (p x a),fun n => ?_⟩
  apply Dyad.le_le _ (Dyad.add_right _ _)
  have z : Thin (stage C 0 n) k :=
    ⟨U,v,fun x t => (q x).mp (stage_open _ t)⟩
  exact clopen_price (stageR _ _ _) (stageL _ _ _) z

theorem covered_from_thin
    (t : ∀ E, Region M E → D₀ E → Thin (fun x => ¬E (σ x)) (S j)) :
    CoversAt σ j D₀ := by
  refine ⟨S j,1,?_,fun E e w => thin_ceiling (t E e w)⟩
  rw [pow,stretch_s]
  have a := strictR (pow j) (pow_pos j)
  rwa [p0] at a

def eventuallyIn (M : Model) (G : M.obj) (x : Real M) :=
  ∃ n, ∀ i, n ≤ i → event M (terms M G i) x

theorem eventuallyR (M : Model) (G : M.obj) : Region M (eventuallyIn M G) := by
  intro Γ A _ x
  apply D.exN
  apply D.allN
  let i := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.le i).imp (x.up.up.v.mem (termsD (V.const _) i))

theorem eventually_full (f : FilterLaw D₀)
    (p : ∃ n, ∀ i, n ≤ i → D₀ (event M (terms M G₀ i))) : D₀ (eventuallyIn M G₀) := by
  obtain ⟨n,t⟩ := p
  obtain ⟨H,q⟩ := seq_exists M (f:=fun i => terms M G₀ (plus n i))
    (termsD (V.const _) ((Num.const _).add (Num.norm (V.root M))))
  have a (i) : D₀ (event M (terms M H i)) := by
    rw [terms,q]
    exact t _ (leP _ _)
  apply f.upward _ _ (intersectionR M H) (eventuallyR M G₀) (f.count H a)
  intro x e
  refine ⟨n,fun j g => ?_⟩
  obtain ⟨i,rfl⟩ := apart g
  have w := e i
  rwa [terms,q] at w

theorem eventually_cheap (ad : AD M) (d : MapD σ) (t : law σ (eventuallyIn M G₀)) (k : N M) :
    ∃ n, Thin (fun x => ¬event M (terms M G₀ n) (σ x)) k := by
  let L₀ := fun n x => eventuallyIn M G₀ (σ x) → ∀ i, n ≤ i → event M (terms M G₀ i) (σ x)
  have r : ChoiceDef M L₀ := by
    intro Γ A _ _ n x
    apply (eventuallyR M G₀ (d x)).imp
    apply D.allN
    let i := Num.norm (V.last A)
    exact (n.up.le i).imp ((d x.up).v.mem (termsD (V.const _) i))
  have l : nested L₀ := fun a _ w b i t => w b i (ll a t)
  have v (x) : ∃ n, L₀ n x := by
    by_cases h : eventuallyIn M G₀ (σ x)
    · obtain ⟨n,u⟩ := h
      exact ⟨n,fun _ => u⟩
    exact ⟨0,fun y => (h y).elim⟩
  obtain ⟨n,q⟩ := eventual_all ad r l v (S k)
  exact ⟨n,((t (S k)).either q).sub fun _ a => or_iff_not_imp_left.mpr
    fun z y => a (y (not_not.mp z) _ (refl _))⟩

end Observation

end Directed
