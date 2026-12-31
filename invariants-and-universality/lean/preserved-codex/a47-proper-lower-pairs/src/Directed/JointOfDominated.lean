import Directed.JointCarrier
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

/-- An arbitrary individual upper sampler yields a sampler with exactly
the joint null law. The same sampler still dominates at all actual roots
on one cone. -/
theorem joint_of_dominated (ad : AD M) (dc : DC M) (g : DegreeMap J)
    (h : imageLaw J P) (t : High J P C) (r : regular F) (s : Sampler μ)
    (d : dominated J F μ P B) :
    ∃ ν, Sampler ν ∧ Same (idealFull (joint J F P)) (law (experiment ν)) ∧
      ∃ Y, dominated J F ν P Y := by
  have u := joint_regular ad g h t r
  obtain ⟨E,e,k⟩ := least_full ad dc (experimentD s) (ideal_coded u.1) (ideal_filter ad u)
  have p := restricted_reverse ad ((imageLaw_iff ad g).mp h) r s d e k
  obtain ⟨Y,y⟩ := k.1
  obtain ⟨Z,z⟩ := r.2.2
  have v : dominated J F (clipLaw μ E) P (join B (join Y Z)) := by
    intro X a R q
    have b := (join_r _ _).trans a
    exact clip_dominated ad e (z X ((join_r _ _).trans b)).1 (d X ((join_l _ _).trans a) _ q)
      (y X ((join_l _ _).trans b) R q)
  exact ⟨_,clipD s e,fun A b => ⟨p _ b,joint_forward ad t (clipD s e) v _ b⟩,_,v⟩

def upperSampler (J : Real M → M.obj) (F : Obs M) (P : Real M) :=
  ∃ μ, Sampler μ ∧ ∃ B, dominated J F μ P B

/-- The reverse joint implication follows without a prior disintegration. -/
theorem uniform_from_upper (ad : AD M) (dc : DC M) (g : DegreeMap J)
    (h : imageLaw J P) (t : High J P C) (r : regular F) (v : upperSampler J F P) :
    ∃ ν, BorelSampler ν ∧ ∃ w : Fn M, Inside w ∧ (∀ j, 0 < w j) ∧
      ∃ D, ∀ B, TLe D B → representsAbove J F ν P B ∧ Available J F ν w P B := by
  obtain ⟨μ,s,B,d⟩ := v
  obtain ⟨ν,l,q,Y,y⟩ := joint_of_dominated ad dc g h t r s d
  obtain ⟨Z,z⟩ := r.2.2
  obtain ⟨ϕ,a,w,b,c,T,_,v⟩ := uniform_observation ad dc g r.1 l (C:=join Z Y)
    (fun X e => (z X ((join_l _ _).trans e)).1)
    (fun X e => y X ((join_r _ _).trans e)) (reverse_joint ad l (fun _ d => (q _ d).mp))
  exact ⟨ϕ,a,w,b,c,T,v⟩

end Observation

end Directed
