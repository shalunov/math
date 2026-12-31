import Directed.CommonOpen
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

theorem detects_all (ad : AD M) (dc : DC M) (a : classD D₀) (d : FilterLaw D₀)
    (t : tested D₀) : ∃ σ, MapD σ ∧ AC D₀ (law σ) := by
  obtain ⟨σ,g,w⟩ := detects_open ad a d t
  refine ⟨σ,g,fun E e u => byContradiction fun l => ?_⟩
  have z : ¬D₀ (fun y => ¬¬E y) := fun b =>
    l (d.upward _ _ (fun x => (e x).neg.neg) e b (fun _ => not_not.mp))
  obtain ⟨τ,q,v,h⟩ := measures_parts ad dc a d t _ (fun x => (e x).neg) z
  obtain ⟨V,y,b⟩ := full_compact ad q h (S 1)
  have r : law σ (OpenAt V 0) := AE.mono u fun x p =>
    not_not.mp fun c => y _ c p
  have j := v _ (openR V 0) (w V r)
  apply not_thin_univ M
  exact (b.either (j (S 1))).sub fun _ _ => em _

def cutLaw (σ : Real M → Real M) (E : Real M → Prop) (X : Real M) :=
  if E (σ X) then σ X else σ (route (fun x => E (σ x)) X)

theorem restrict_law (ad : AD M) (dc : DC M) (a : classD D₀) (d : FilterLaw D₀)
    (r : ¬D₀ (fun _ => False)) (g : MapD σ) (w : AC D₀ (law σ)) :
    ∃ τ, MapD τ ∧ Same D₀ (law τ) := by
  obtain ⟨E,e,u⟩ := least_full ad dc g a d
  let G := fun x => E (σ x)
  have p : Region M G := fun x => e (g x)
  have t : Positive G := by
    apply byContradiction
    intro b
    have h : law σ (fun y => ¬E y) := fun k =>
      (show Thin G k from not_not.mp (fun l => b ⟨k,l⟩)).sub (fun _ => not_not.mp)
    exact r (d.upward _ _ (fun y => (e y).and (e y).neg) (fun _ => D.no _)
      (d.inter _ _ e (fun y => (e y).neg) u.1 (w _ (fun y => (e y).neg) h))
      (fun _ s => s.2 s.1))
  refine ⟨cutLaw σ E,fun x => branchD (p x) (g x) (g (routeD p x)),fun B b => ?_⟩
  have z : Region M (fun y => E y → B y) := fun y => (e y).imp (b y)
  constructor
  · intro l
    have q := u.2 _ b l
    apply AE.mono (AE.both q ((route_hits ad p t).both
      (route_pull ad (fun x => z (g x)) q G)))
    rintro x ⟨v,h,c⟩
    unfold cutLaw
    split
    · exact v (by assumption)
    exact c h
  intro l
  have j : D₀ (fun y => E y → B y) := by
    apply w _ z
    apply AE.mono l
    intro x h k
    rwa [cutLaw,ite_eq_left k] at h
  exact d.upward _ _ (fun x => (e x).and (z x)) b (d.inter _ _ e z u.1 j)
    (fun _ h => h.2 h.1)

end Game

end Observation

end Directed
