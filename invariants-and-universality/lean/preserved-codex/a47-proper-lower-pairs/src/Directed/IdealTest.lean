import Directed.ConeIdeal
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

variable {A₀ : Real M → Real M → Prop}

/-- A single lower parameter decides the cone value at every higher
input above that parameter joined with the tape, almost surely. -/
theorem decide_above (ad : AD M) (r : BiRegion M A₀) (v : degreeClosed A₀) :
    ∃ C, AE (fun t => ∀ X, TLe (join C t) X → (A₀ t X ↔ OnCone (A₀ t))) := by
  let E₀ := fun t X => A₀ t X ↔ OnCone (A₀ t)
  have s : BiRegion M E₀ := fun t x => (r t x).iff (coneD r t)
  have l (t) : OnCone (E₀ t) := by
    by_cases d : OnCone (A₀ t)
    · obtain ⟨C,p⟩ := d
      exact ⟨C,fun X u => ⟨fun _ => ⟨C,p⟩,fun _ => p X u⟩⟩
    obtain ⟨C,q⟩ := negativeCone ad r v t d
    exact ⟨C,fun X u => ⟨fun a => (q X u a).elim,fun a => (d a).elim⟩⟩
  exact fairBound ad s (certain l)

theorem sectionD (d : Coded F) (r : BiRegion M A₀) :
    BiRegion M (fun t X => F X (A₀ t)) := by
  intro Γ A t X a b
  exact evaluation (Z:=fun z => A₀ (t z)) d b
    (fun _ => fun y => r (RV.const _) y) (r a.up.up (RV.view (V.last _)))

theorem fair_sections (ad : AD M) (p : probability D₀) (r : BiRegion M A₀)
    (u : ∀ x, AE (fun t => A₀ t x)) : AE (fun t => D₀ (A₀ t)) := by
  obtain ⟨σ,s,q⟩ := p
  let L₀ := fun x t => A₀ t (σ x)
  have w : BiRegion M L₀ := fun x t => r t (s x)
  exact (Labels.ae_reverse ad w (certain fun x => u (σ x))).mono
    fun t e => (q _ (fun x => r (RV.const t) x)).mpr e

/-- Stronger than the open-test condition. Every jointly internal
relation with fair conull sections in the first coordinate works. -/
theorem test_condition (ad : AD M) (d : regular F) (r : BiRegion M A₀)
    (u : ∀ x, AE (fun t => A₀ t x)) : AE (fun t => idealFull F (A₀ t)) := by
  obtain ⟨h,f,B,q⟩ := d
  have l : degreeClosed (fun t X => F X (A₀ t)) :=
    fun t X Y e => (f X Y e _ (fun x => r (RV.const t) x)).mp
  obtain ⟨C,v⟩ := decide_above ad (sectionD h r) l
  obtain ⟨p,s⟩ := q _ (join_l B C)
  apply ((v.both s).both (fair_sections ad p r u)).mono
  rintro t ⟨⟨w,y⟩,j⟩
  exact (w _ (join_le ((join_r _ _).trans (join_l _ _)) (join_r _ _))).mp
    ((y _ (fun x => r (RV.const t) x)).mpr j)

theorem forward_test (ad : AD M) (d : Same (idealFull F) (law σ)) (s : MapD σ)
    (r : BiRegion M A₀) (u : ∀ x, AE (fun t => A₀ t x)) :
    AE (fun t => idealFull F (A₀ t)) :=
  fair_sections ad ⟨σ,s,d⟩ r u

theorem joint_test (ad : AD M) (g : DegreeMap J) (h : imageLaw J P)
    (t : High J P C) (z : regular F)
    (r : BiRegion M A₀) (u : ∀ x, AE (fun t => A₀ t x)) :
    AE (fun t => idealFull (joint J F P) (A₀ t)) :=
  test_condition ad (joint_regular ad g h t z) r u

end Observation

end Directed
