import Directed.JointOfDominated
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

def coversRoots (J : Real M → M.obj) (F : Obs M)
    (μ : Real M → Real M → Real M) (P B R : Real M) :=
  ∀ X, TLe B X → Root J P X R → ∀ I, law (μ R) (event M I) → F X (event M I)

theorem coversRootsD (g : DegreeMap J) (a : Coded F) (s : Sampler μ)
    (P B : Real M) : Region M (coversRoots J F μ P B) := by
  intro Γ A _ r
  apply allR
  let x := RV.view (V.last A)
  apply (D.TLe (RV.const B) x).imp
  apply (rootD g P x r.up).imp
  apply D.all
  let I := V.last A.up
  apply D.imp _ (a x.up I)
  apply aeD
  exact (s r.up.up.up.up.up (RV.view (V.last _))).v.mem I.up.up.up

theorem root_criterion (ad : AD M) (t : High J P C)
    (g : DegreeMap J) (a : Coded F) (s : Sampler μ) :
    (∃ Y, dominated J F μ P Y) ↔ ∃ B, AE (coversRoots J F μ P B) := by
  constructor
  · rintro ⟨Y,y⟩
    exact ⟨Y,certain fun _ X e r I => y X e _ r _ (eventD M I)⟩
  rintro ⟨B,u⟩
  obtain ⟨Z,z⟩ := all_roots_avoid ad t (coversRootsD g a s P B) u
  refine ⟨join Z B,fun X h R l E e => ?_⟩
  obtain ⟨I,rfl⟩ := coded_event e
  exact z X ((join_l _ _).trans h) R l X ((join_r _ _).trans h) l I

theorem necessary (ad : AD M) (t : High J P C) (g : DegreeMap J) (a : Coded F)
    (s : Sampler μ) (k : representsAbove J F μ P B) :
    ∃ Y, dominated J F μ P Y := by
  obtain ⟨Q,q⟩ := k
  apply (root_criterion ad t g a s).mpr
  refine ⟨join B Q,q.mono ?_⟩
  intro R v X h r I l
  have x := v (join X (join P R)) (join_le (((join_r _ _).trans h).trans (join_l _ _))
    (join_r _ _))
  exact (x _ (eventD M I)).mpr l X ⟨(join_l _ _).trans h,r.2,rfl⟩

theorem upper_iff (ad : AD M) (dc : DC M) (g : DegreeMap J) (h : imageLaw J P)
    (t : High J P C) (r : regular F) :
    upperSampler J F P ↔ ∃ ν, BorelSampler ν ∧ ∃ w : Fn M, Inside w ∧ (∀ j, 0 < w j) ∧
      ∃ D, ∀ B, TLe D B → representsAbove J F ν P B ∧ Available J F ν w P B := by
  refine ⟨uniform_from_upper ad dc g h t r,?_⟩
  rintro ⟨ν,b,_,_,_,D,f⟩
  exact ⟨ν,b.1,necessary ad t g r.1 b.1 (f _ (TLe.refl D)).1⟩

end Observation

end Directed
