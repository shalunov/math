import Directed.JointCoded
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

def idealFull (F : Obs M) : FullClass M := fun E => OnCone (fun X => F X E)

def regular (F : Obs M) := Coded F ∧
  (∀ X Y, degree X = degree Y → Same (F X) (F Y)) ∧
  OnCone (fun X => probability (F X) ∧ StableAt F X)

theorem joint_regular (ad : AD M) (g : DegreeMap J) (h : imageLaw J P)
    (t : High J P C) (u : regular F) : regular (joint J F P) := by
  obtain ⟨b,s⟩ := Labels.image_stability ad g h
  obtain ⟨r,i,x,y⟩ := u
  refine ⟨joint_coded g r P,joint_invariant g i P,join C (join b x),fun X v => ?_⟩
  have z := (join_r _ _).trans v
  obtain ⟨a,p⟩ := y X ((join_r _ _).trans z)
  exact ⟨joint_probability ad g t ((join_l _ _).trans v) a,joint_stable (s _ ((join_l _ _).trans z)) p P⟩

theorem ideal_coded (h : Coded F) : classD (idealFull F) := by
  intro Γ A _ v
  apply D.exR
  apply allR
  let x := RV.view (V.last A.up)
  exact (D.TLe (RV.view (V.last A)).up x).imp (h x v.up.up)

theorem proper (u : regular F) : ¬idealFull F (fun _ => False) := by
  obtain ⟨C,q⟩ := u.2.2
  rintro ⟨B,m⟩
  obtain ⟨σ,_,w⟩ := (q _ (join_l C B)).1
  have e : law σ (fun _ => False) := (w _ (fun _ => D.no _)).mp (m _ (join_r _ _))
  exact (AE.exists_mem e).choose_spec

theorem ideal_filter (ad : AD M) (u : regular F) : FilterLaw (idealFull F) := by
  obtain ⟨h,_,C,q⟩ := u
  have b (X) (l : TLe C X) := ((q X l).1.filter ad)
  constructor
  · exact ⟨C,fun X l => (b X l).full⟩
  · intro G a
    let L₀ := fun i X => ∀ Y, TLe X Y → F Y (event M (terms M G i))
    have d : ChoiceDef M L₀ := by
      intro Γ A _ _ i x
      apply allR
      let y := RV.view (V.last A)
      exact (D.TLe x.up y).imp (h y (termsD (V.const _) i.up))
    obtain ⟨I,r⟩ := real_choice ad d a
    refine ⟨join C (bankTape M I),fun X l => (b X ((join_l _ _).trans l)).count G ?_⟩
    exact fun i => r i X ((bank_le I i).trans ((join_r _ _).trans l))
  · rintro E E' d e ⟨B,a⟩ ⟨Y,r⟩
    refine ⟨join C (join B Y),fun X l => ?_⟩
    have p := (join_r _ _).trans l
    exact (b _ ((join_l _ _).trans l)).inter E E' d e
      (a _ ((join_l _ _).trans p)) (r _ ((join_r _ _).trans p))
  rintro E E' d e ⟨B,a⟩ z
  exact ⟨join C B,fun X l => (b X ((join_l _ _).trans l)).upward E E' d e
    (a X ((join_r _ _).trans l)) z⟩

end Observation

end Directed
