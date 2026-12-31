import Directed.DeletedFamily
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

variable {O : Real M} {d : Design M}

def good (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (w : Fn M) (P B K R : Real M) :=
  MartinLof P R ∧ ∀ O, TLe (join K (join P R)) O →
    Same (family J F P B R O) (law (μ R)) ∧
    (∀ m I, Same (remainder J F P B R O m I) (law (μ R))) ∧
    ∀ j, 0 < j → copies J F (μ R) (w j) j B (join P R) O

def uniformFamilies (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (w : Fn M) (P B : Real M) :=
  ∃ K : Real M, AE (good J F μ w P B K) ∧
    ∀ R S, good J F μ w P B K R → good J F μ w P B K S →
      degree (join P R) = degree (join P S) → Same (law (μ R)) (law (μ S))

theorem equivalent {K : Real M} (r : good J F μ w₀ P B K R)
    (s : good J F μ w₀ P B K T) (e : degree (join P R) = degree (join P T)) :
    Same (law (μ R)) (law (μ T)) := by
  let O := join (join K (join P R)) (join K (join P T))
  have a := (r.2 O (join_l _ _)).1
  have b := (s.2 O (join_r _ _)).1
  have h : family J F P B R O = family J F P B T O := by
    unfold family inFiber
    simp only [e,join_congr _ e]
  rw [h] at a
  exact a.symm.trans b

theorem uniform_families (c : conclusions d J F μ w₀ P C B Q) :
    uniformFamilies J F μ w₀ P B := by
  obtain ⟨K,p⟩ := c
  refine ⟨K,p.mono ?_,fun _ _ => equivalent⟩
  rintro R ⟨a,r⟩
  refine ⟨a,fun O b => ?_⟩
  obtain ⟨s,y⟩ := r O b
  have v (j) (l : 0 < j) := copies_at (y j l)
  exact ⟨s,deletion s v,v⟩

end Observation

end Directed
