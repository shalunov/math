import Directed.ObservationExclusion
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
open LeastPredecessor.Internal IU8114.Finite FirstJump.Minima.Internal _root_.Edge
variable {T₀ : N M → N M → Real M → Prop}

/-- The sampler in the disintegration itself dominates each individual
field on one cone, simultaneously at all of its actual roots. -/
theorem individual {K L : Real M → M.obj} (ad : AD M)
    (field : DegreeMap K) (v : doubleBound L) (a : imageLaw K P)
    (g : DegreeMap J) (e : ∀ x y, L x = degree y → J x = K y)
    (t : High J P C) (r : regular F) (u : prepared J F P μ) :
    ∃ B, dominated J F μ P B := by
  obtain ⟨B,b⟩ := exclude_bad ad field v a e u.1.1 F
  obtain ⟨V,w⟩ := u.2.2.2
  obtain ⟨T,q⟩ := r.2.2
  apply (root_criterion ad t g r.1 u.1.1).mpr
  refine ⟨join B (join V T),fun k => ?_⟩
  have h : Thin (badRoot J F P B μ) k := byContradiction fun z => b ⟨k,z⟩
  apply h.sub
  intro R z
  apply byContradiction
  intro d
  apply z
  intro X l f I m
  have p := (join_r _ _).trans l
  obtain ⟨y,h₁,h₂⟩ := w X ((join_l _ _).trans p) R f
  exact byContradiction fun n => d ⟨X,(join_l _ _).trans l,f,y,I,m,n,
    protected_mass ad u.1.1 (q X ((join_r _ _).trans p)).1 h₁ h₂ n⟩

theorem sampler_domination {K L : Real M → M.obj} (ad : AD M) (dc : DC M)
    (field : DegreeMap K) (v : doubleBound L) (a : imageLaw K P)
    (g : DegreeMap J) (e : ∀ x y, L x = degree y → J x = K y)
    (h : imageLaw J P) (t : High J P C) (r : regular F) (z : OnCone (visible J F)) :
    ∃ μ, BorelSampler μ ∧ Same (idealFull (joint J F P)) (law (experiment μ)) ∧
      represented J F μ P ∧ ∃ B, dominated J F μ P B := by
  obtain ⟨μ,s⟩ := prepare ad dc g h t r z
  exact ⟨μ,s.1,s.2.1,s.2.2.1,individual ad field v a g e t r s⟩

/-- The observation clause with no individual-comparison, chart,
representability or protection hypothesis. -/
theorem ordinary_observation {K L : Real M → M.obj} (ad : AD M) (dc : DC M)
    (field : DegreeMap K) (l : DegreeMap L) (v : doubleBound L) (a : imageLaw K P) :
    ∃ J : Real M → M.obj, DegreeMap J ∧ (∀ x y, L x = degree y → J x = K y) ∧
      imageLaw J P ∧ OnCone (readsUpper J) ∧ (∃ C, High J P C) ∧
      ∀ F, regular F → OnCone (visible J F) → observationCase J F P := by
  obtain ⟨J,g,e,h,t,⟨C,u⟩,w⟩ := ordinary_criterion ad dc field l v a
  refine ⟨J,g,e,h,t,⟨C,u⟩,fun F r z => ?_⟩
  obtain ⟨μ,s,_,_,b⟩ := sampler_domination ad dc field v a g e h u r z
  exact (w F r).mp ⟨μ,s.1,b⟩

end Game

end Observation

end Directed
