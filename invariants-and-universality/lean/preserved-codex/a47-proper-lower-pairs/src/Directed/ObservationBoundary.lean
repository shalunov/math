import Directed.ObservationFailure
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

/-- The forward implication on joint null events suffices. A single
cutoff at which the protected counterexamples are null suffices too.
In the other direction the Borel conditional kernel itself certifies
these tests. -/
def passesObservation (J : Real M → M.obj) (F : Obs M) (P : Real M) :=
  ∃ μ, BorelSampler μ ∧ AC (idealFull (joint J F P)) (law (experiment μ)) ∧
    ∃ B, ¬Positive (badRoot J F P B μ)

theorem meets_test (ad : AD M) (g : DegreeMap J) (a : Coded F)
    (c : observationCase J F P) : passesObservation J F P := by
  obtain ⟨ν,b,_,_,_,p⟩ := c
  obtain ⟨C,_,_,t,w⟩ := p P P
  obtain ⟨k,v⟩ := (w C (TLe.refl _)).2.2
  have r : representsAbove J F ν P C := ⟨k,v.mono fun _ z T h => (z.2 T h).1⟩
  obtain ⟨Y,y⟩ := necessary ad t g a b.1 r
  exact ⟨ν,b,joint_forward ad t b.1 y,Y,bad_impossible y⟩

theorem test_suffices (ad : AD M) (g : DegreeMap J) (h : imageLaw J P) (t : High J P C)
    (r : regular F) (v : OnCone (visible J F)) (z : passesObservation J F P) :
    upperSampler J F P := by
  obtain ⟨μ,s,q,B,b⟩ := z
  exact byContradiction fun p => b (obstruction_mass ad g h t r v s.1 q p B)

/-- Ordinary maps, stable visible nonzero fields and no upper-law
assumption. The right-to-left direction of the final equivalence is
necessary even for this particular concrete design. -/
theorem ordinary_observation_test {K L : Real M → M.obj} (ad : AD M) (dc : DC M)
    (field : DegreeMap K) (l : DegreeMap L) (v : doubleBound L) (a : imageLaw K P) :
    ∃ J : Real M → M.obj, DegreeMap J ∧ (∀ x y, L x = degree y → J x = K y) ∧
      imageLaw J P ∧ OnCone (readsUpper J) ∧ (∃ C, High J P C) ∧
      ∀ F, regular F → OnCone (visible J F) →
        (passesObservation J F P ↔ observationCase J F P) := by
  obtain ⟨J,g,e,h,t,⟨C,u⟩,q⟩ := ordinary_criterion ad dc field l v a
  exact ⟨J,g,e,h,t,⟨C,u⟩,fun F r b =>
    ⟨fun s => (q F r).mp (test_suffices ad g h u r b s),meets_test ad g r.1⟩⟩

end Observation

end Directed
