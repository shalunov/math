import Directed.UniformObservation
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

variable {ν : Real M → Real M → Real M} {d : Design M}

/-- The full join and rectangle conclusions use the same cutoff, the
same domain of good roots, and every positive precision at every upper.
The design's record alternative retains its original exact scope. -/
def conclusions (d : Design M) (J : Real M → M.obj) (F : Obs M)
    (ν : Real M → Real M → Real M) (w : Fn M) (P C B Q : Real M) :=
  ∃ k, AE (fun R => MartinLof P R ∧ ∀ O, TLe (join k (join P R)) O →
    Same (family J F P B R O) (law (ν R)) ∧
    ∀ j, 0 < j → d.AtUpper J F ν w P C B Q R O j)

theorem combine (r : representsAbove J F ν P B) (t : d.UpperLaw J F ν w₀ P C B Q) :
    conclusions d J F ν w₀ P C B Q := by
  obtain ⟨X,p⟩ := r
  obtain ⟨Y,q⟩ := t
  refine ⟨join X Y,(p.both q).mono ?_⟩
  rintro R ⟨a,b,c⟩
  exact ⟨b,fun O h => ⟨a O ((join_le ((join_l _ _).trans (join_l _ _)) (join_r _ _)).trans h),
    c O ((join_le ((join_r _ _).trans (join_l _ _)) (join_r _ _)).trans h)⟩⟩

/-- This receiver uses precisely the individual comparison and joint
null implication. No bound, coverage, maximality or width is an input.
The kernel and widths precede even the choice of lower-row parameter. -/
theorem ordinary_observations {K L : Real M → M.obj} (ad : AD M) (dc : DC M)
    (field : DegreeMap K) (l : DegreeMap L) (v : doubleBound L) (a : imageLaw K P) :
    ∃ J : Real M → M.obj, DegreeMap J ∧ (∀ x y, L x = degree y → J x = K y) ∧
      imageLaw J P ∧ OnCone (readsUpper J) ∧
      ∀ F, Coded F → (∀ x y, degree x = degree y → Same (F x) (F y)) →
        OnCone (fun X => probability (F X) ∧ StableAt F X) →
        ∀ μ, Sampler μ → represented J F μ P → (∃ C, dominated J F μ P C) →
          ∃ ν, BorelSampler ν ∧ ∃ w : Fn M, Inside w ∧ (∀ j, 0 < w j) ∧
            ∀ Q A₀, ∃ C, TLe A₀ C ∧ TLe Q C ∧ High J P C ∧
              ∀ B, TLe C B → (Product.design M).PrefixLaw J P C B ∧
                conclusions (Product.design M) J F ν w P C B Q := by
  obtain ⟨J,g,i,h,o,z⟩ := Product.ordinary_stable ad field l v a
  refine ⟨J,g,i,h,o,?_⟩
  rintro F f y ⟨A₁,p⟩ μ s m ⟨A₂,r⟩
  obtain ⟨ν,b,w,u,t,D,k,c⟩ := uniform_observation ad dc g f s (C:=join A₁ A₂)
    (fun X l => (p _ ((join_l _ _).trans l)).1) (fun X l => r X ((join_r _ _).trans l)) m
  refine ⟨ν,b,w,u,t,fun Q A₀ => ?_⟩
  obtain ⟨C,q,v₀,high,pr,_,_,gen⟩ := z Q (join A₀ D)
  refine ⟨C,(join_l _ _).trans q,v₀,high,fun B e => ⟨pr _ e,?_⟩⟩
  have l := ((join_r _ _).trans q).trans e
  obtain ⟨j,i₀⟩ := c _ l
  have y₀ := (join_l _ _).trans (k.trans l)
  exact combine j (gen F ν w f y b.1 u B e (fun X g => (p X (y₀.trans g)).2) i₀)

end Observation

end Directed
