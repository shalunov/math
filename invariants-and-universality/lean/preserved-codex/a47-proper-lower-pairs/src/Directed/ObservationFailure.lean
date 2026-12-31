import Directed.ProtectedMass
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

/-- Tests are relative to one joint experiment. The root is actual for
the same X that witnesses the failed domination and its protected mass. -/
def badRoot (J : Real M → M.obj) (F : Obs M) (P B : Real M)
    (μ : Real M → Real M → Real M) (R : Real M) :=
  ∃ X, TLe B X ∧ Root J P X R ∧ Edge.Weak X R ∧
    ∃ I, law (μ R) (event M I) ∧ ¬F X (event M I) ∧ singularMass X P R μ I

theorem obstruction_mass (ad : AD M) (g : DegreeMap J) (h : imageLaw J P)
    (t : High J P C) (r : regular F) (v : OnCone (visible J F))
    (s : Sampler μ) (q : AC (idealFull (joint J F P)) (law (experiment μ)))
    (z : ¬upperSampler J F P) (B : Real M) : Positive (badRoot J F P B μ) := by
  obtain ⟨A₀,a⟩ := joint_protection ad g h t r (experimentD s) q
  obtain ⟨Y,y⟩ := v
  obtain ⟨Z,p⟩ := r.2.2
  let D₁ := join B (join C (join A₀ (join Y Z)))
  apply byContradiction
  intro d
  apply z
  refine ⟨μ,s,(root_criterion ad t g r.1 s).mpr ⟨D₁,fun k => ?_⟩⟩
  have b : Thin (badRoot J F P B μ) k := not_not.mp fun e => d ⟨k,e⟩
  apply b.sub
  intro R w
  apply byContradiction
  intro u
  apply w
  intro X l f I m
  have i := (join_r _ _).trans l
  have j := (join_r _ _).trans i
  have o := (join_r _ _).trans j
  apply byContradiction
  intro n
  exact u ⟨X,(join_l _ _).trans l,f,Edge.actual_weak ad t ((join_l _ _).trans i) f,I,m,n,
    protected_mass ad s (p X ((join_r _ _).trans o)).1 (y X ((join_l _ _).trans o) _ f.2)
      (a X ((join_l _ _).trans j) R f) n⟩

theorem bad_impossible (d : dominated J F μ P B) :
    ¬Positive (badRoot J F P B μ) := by
  rintro ⟨k,u⟩
  apply u
  have e := (certain (M:=M) (F:=fun _ => True) (fun _ => trivial)) k
  apply e.sub
  rintro R ⟨X,l,f,_,I,m,n,_⟩ _
  exact n (d X l R f _ (eventD M I) m)

end Observation

end Directed
