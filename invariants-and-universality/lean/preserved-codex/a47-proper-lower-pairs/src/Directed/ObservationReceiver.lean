import Directed.UniformFamilies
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

/-- Uniform widths, the complete family conclusion including deletion
and the directed estimates all use one kernel. The input probability
class and the individual comparison are earlier parts of the argument. -/
theorem conditional_observations {K L : Real M → M.obj} (ad : AD M) (dc : DC M)
    (field : DegreeMap K) (l : DegreeMap L) (v : doubleBound L) (a : imageLaw K P) :
    ∃ J : Real M → M.obj, DegreeMap J ∧ (∀ x y, L x = degree y → J x = K y) ∧
      imageLaw J P ∧ OnCone (readsUpper J) ∧
      ∀ F, regular F → ∀ μ, Sampler μ →
        Same (idealFull (joint J F P)) (law (experiment μ)) → (∃ C, dominated J F μ P C) →
        ∃ ν, BorelSampler ν ∧ ∃ w : Fn M, Inside w ∧ (∀ j, 0 < w j) ∧
          ∀ Q A₀, ∃ C, TLe A₀ C ∧ TLe Q C ∧ High J P C ∧
            ∀ B, TLe C B → (Product.design M).PrefixLaw J P C B ∧
              uniformFamilies J F ν w P B ∧ conclusions (Product.design M) J F ν w P C B Q := by
  obtain ⟨J,g,i,h,t,b⟩ := ordinary_observations ad dc field l v a
  refine ⟨J,g,i,h,t,?_⟩
  rintro F ⟨f,u,p⟩ μ s r d
  obtain ⟨ν,y,w,q,e,c⟩ := b F f u p μ s (reverse_joint ad s (fun _ z => (r _ z).mp)) d
  refine ⟨ν,y,w,q,e,fun Q A₀ => ?_⟩
  obtain ⟨C,x,y,t,b⟩ := c Q A₀
  exact ⟨C,x,y,t,fun B l => ⟨(b _ l).1,uniform_families (b _ l).2,(b _ l).2⟩⟩

end Observation

end Directed
