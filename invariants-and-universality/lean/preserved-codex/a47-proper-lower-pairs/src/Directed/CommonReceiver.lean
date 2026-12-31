import Directed.CommonIdeal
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

theorem ideal_probability (ad : AD M) (dc : DC M) (a : classD D₀) (d : FilterLaw D₀)
    (r : ¬D₀ (fun _ => False)) (t : tested D₀) : probability D₀ := by
  obtain ⟨σ,g,w⟩ := detects_all ad dc a d t
  exact restrict_law ad dc a d r g w

theorem represents_field (ad : AD M) (dc : DC M) (r : regular F) :
    probability (idealFull F) :=
  ideal_probability ad dc (ideal_coded r.1) (ideal_filter ad r) (proper r)
    (fun _ => test_condition ad r)

theorem borel_law (ad : AD M) (p : probability D₀) :
    ∃ W, Same D₀ (law (decodeLaw W)) := by
  obtain ⟨σ,g,w⟩ := p
  obtain ⟨C,τ,_,u,h⟩ := version ad g
  have e : AE (fun x => σ x = decodeLaw C x) := h.mono fun x t =>
    t.trans (reads_unique (u x) (reads_total C x).choose_spec)
  refine ⟨C,fun E d => ?_⟩
  rw [w E d]
  exact ⟨fun a => (AE.both e a).mono fun _ b => b.1 ▸ b.2,
    fun a => (AE.both e a).mono fun _ b => b.1.symm ▸ b.2⟩

theorem field_law (ad : AD M) (dc : DC M) (r : regular F) :
    ∃ W, Same (idealFull F) (law (decodeLaw W)) ∧
      OnCone (fun X => F X (protectedAt X (decodeLaw W))) := by
  obtain ⟨W,e⟩ := borel_law ad (represents_field ad dc r)
  exact ⟨W,e,protection_all ad (fun x => lawD (RV.const W) x)
    (fun _ d => (e _ d).mpr) r⟩

def protectedJoint (J : Real M → M.obj) (F : Obs M) (P W : Real M) :=
  Same (idealFull (joint J F P)) (law (decodeLaw W)) ∧
    (∀ E, Region M E → (law (decodeLaw W) (fun z => E (fstTape z)) ↔ AE E)) ∧
    OnCone (fun X => ∀ R, Root J P X R → Edge.Weak X R ∧
      AC (F X) (outputLaw (join X (join P R))) ∧
        F X (fun v => protectedAt X (decodeLaw W) (join R v)))

theorem joint_law (ad : AD M) (dc : DC M) (g : DegreeMap J) (h : imageLaw J P)
    (t : High J P C) (r : regular F) (v : OnCone (visible J F)) :
    ∃ W, protectedJoint J F P W := by
  obtain ⟨W,e,B,b⟩ := field_law ad dc (joint_regular ad g h t r)
  obtain ⟨Y,y⟩ := v
  refine ⟨W,e,fun E d => ?_,join C (join B Y),fun X x R p => ?_⟩
  · exact (e (fun z => E (fstTape z)) (fun z => d (fstD z))).symm.trans
      (marginal_fair ad t ((imageLaw_iff ad g).mp h) r d)
  have u := (join_r _ _).trans x
  exact ⟨Edge.actual_weak ad t ((join_l _ _).trans x) p,
    y _ ((join_r _ _).trans u) _ p.2,b _ ((join_l _ _).trans u) R p⟩

theorem ordinary_joint_law {K L : Real M → M.obj} (ad : AD M) (dc : DC M)
    (field : DegreeMap K) (l : DegreeMap L) (v : doubleBound L) (a : imageLaw K P) :
    ∃ J : Real M → M.obj, DegreeMap J ∧ (∀ x y, L x = degree y → J x = K y) ∧
      imageLaw J P ∧ OnCone (readsUpper J) ∧ (∃ C, High J P C) ∧
      ∀ F, regular F → OnCone (visible J F) → ∃ W, protectedJoint J F P W := by
  obtain ⟨J,g,e,h,t,⟨C,u⟩,_⟩ := ordinary_criterion ad dc field l v a
  exact ⟨J,g,e,h,t,⟨C,u⟩,fun _ r z => joint_law ad dc g h u r z⟩

end Game

end Observation

end Directed
