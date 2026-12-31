import Directed.UpperNecessity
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

def observationCase (J : Real M → M.obj) (F : Obs M) (P : Real M) :=
  ∃ ν, BorelSampler ν ∧ ∃ w : Fn M, Inside w ∧ (∀ j, 0 < w j) ∧
    ∀ Q A₀, ∃ C, TLe A₀ C ∧ TLe Q C ∧ High J P C ∧
      ∀ B, TLe C B → (Product.design M).PrefixLaw J P C B ∧
        uniformFamilies J F ν w P B ∧ conclusions (Product.design M) J F ν w P C B Q

theorem case_requires_upper (ad : AD M) (g : DegreeMap J) (a : Coded F)
    (c : observationCase J F P) : upperSampler J F P := by
  obtain ⟨ν,b,_,_,_,p⟩ := c
  obtain ⟨C,_,_,t,w⟩ := p P P
  obtain ⟨k,v⟩ := (w C (TLe.refl _)).2.2
  have r : representsAbove J F ν P C :=
    ⟨k,v.mono fun _ z T h => (z.2 T h).1⟩
  exact ⟨ν,b.1,necessary ad t g a b.1 r⟩

/-- Exact remaining observation condition for the ordinary maps.
An individual upper law is necessary and sufficient. In particular the
joint null implication, widths, finite lists and deletion properties
are all consequences. The record alternative is kept separate. -/
theorem ordinary_criterion {K L : Real M → M.obj} (ad : AD M) (dc : DC M)
    (field : DegreeMap K) (l : DegreeMap L) (v : doubleBound L) (a : imageLaw K P) :
    ∃ J : Real M → M.obj, DegreeMap J ∧ (∀ x y, L x = degree y → J x = K y) ∧
      imageLaw J P ∧ OnCone (readsUpper J) ∧ (∃ C, High J P C) ∧
      ∀ F, regular F → (upperSampler J F P ↔ observationCase J F P) := by
  obtain ⟨J,g,e,h,t,w⟩ := conditional_observations ad dc field l v a
  obtain ⟨J',_,e',_,_,p⟩ := Product.ordinary_stable ad field l v a
  have y : J' = J := by
    funext X
    obtain ⟨Y,u⟩ := l.2.1 X
    exact (e' X Y u).trans (e X Y u).symm
  subst J'
  obtain ⟨C,_,_,u,_⟩ := p P P
  refine ⟨J,g,e,h,t,⟨C,u⟩,fun F r => ⟨?_,case_requires_upper ad g r.1⟩⟩
  rintro ⟨μ,s,B,b⟩
  obtain ⟨ν,d,q,m⟩ := joint_of_dominated ad dc g h u r s b
  exact w F r ν d q m

end Observation

end Directed
