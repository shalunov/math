import Directed.FiberEnumeration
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

theorem good_prefix (ad : AD M) (dc : DC M) (d : MapD σ) (h : Coded F)
    (p : ∀ X, TLe B X → probability (F X)) (t : AC (law σ) (family J F P B R T))
    (l : ∀ X, inFiber J B (join P R) T X → ∃ i, entry M I i = X)
    (j : N M) : ∃ n, 0 < n ∧ CoversAt σ j (unionClass F I n) := by
  by_cases v : ∀ n, ∃ H, M.mem H (events M) ∧ against F σ I j n H
  · obtain ⟨G,u⟩ := select_objects dc (againstD d h I j) v
    have q : family J F P B R T (eventuallyIn M G) := by
      intro X a
      obtain ⟨i,w⟩ := l X a
      apply eventually_full ((p X a.1).filter ad)
      refine ⟨S i,fun n b => ?_⟩
      rw [←w]
      exact (u n).2.1 i (Sle.mp b)
    obtain ⟨n,y⟩ := eventually_cheap ad d (t _ (eventuallyR M G) q) (S j)
    exact ((u n).2.2 y).elim
  obtain ⟨n,w⟩ := not_forall.mp v
  refine ⟨S n,ltS.mpr (zle _),covered_from_thin ?_⟩
  intro E e b
  obtain ⟨H,m,rfl⟩ := normalized e
  exact byContradiction fun u => w ⟨H,m,fun i a => b i (tll a (le_of_lt (next n))),u⟩

/-- Finite exhaustion of the countable inverse family. This step
uses only one direction of the full-family equality. -/
theorem finite_list (ad : AD M) (dc : DC M) (g : DegreeMap J) (h : Coded F)
    (s : Sampler μ) (p : ∀ X, TLe B X → probability (F X))
    (t : AC (law (μ R)) (family J F P B R T)) (j : N M) :
    ∃ n, listedAt J F μ P B R T j n := by
  obtain ⟨I,v,l⟩ := family_enumerate ad g (family_has_vertex t)
  obtain ⟨n,q,z⟩ := good_prefix ad dc (fun x => s (RV.const R) x) h p t l j
  exact ⟨n,q,I,fun i _ => v i,z⟩

theorem upper_lists (ad : AD M) (dc : DC M) (g : DegreeMap J) (h : Coded F)
    (s : Sampler μ) (p : ∀ X, TLe B X → probability (F X))
    (d : dominated J F μ P B) (m : represented J F μ P) :
    ∃ Q, AE (fun R => ∀ T, TLe (join Q (join P R)) T →
      Same (family J F P B R T) (law (μ R)) ∧
      ∀ j, ∃ n, listedAt J F μ P B R T j n) := by
  obtain ⟨Q,u⟩ := full_family ad dc g h s p d m
  exact ⟨Q,u.mono fun _ r T w => ⟨r T w,finite_list ad dc g h s p
    (fun _ e => (r T w _ e).mp)⟩⟩

theorem observation_widths (ad : AD M) (dc : DC M) (g : DegreeMap J) (h : Coded F)
    (s : Sampler μ) (p : ∀ X, TLe C X → probability (F X))
    (d : dominated J F μ P C) (m : represented J F μ P) :
    ∃ U B, ∃ w : Fn M, TLe C B ∧ Positive (safe U) ∧ Inside w ∧ (∀ j, 0 < w j) ∧
      Sampler (fun R => μ (route (safe U) R)) ∧
      ∀ Y, TLe B Y → Available J F (fun R => μ (route (safe U) R)) w P Y := by
  apply width_schedule ad g h s
  intro B b j _
  obtain ⟨Q,u⟩ := upper_lists ad dc g h s (B:=B) (fun X a => p X (b.trans a))
    (fun X a => d X (b.trans a)) m
  exact u.mono fun R r c => ⟨join c (join Q (join P R)),join_l _ _,(r _ (join_r _ _)).2 j⟩

end Observation

end Directed
