import Directed.ApproxNull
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

theorem effective_hull (ad : AD M) (d : Stages X T₀) (p : ∀ k, Thin (PiThree T₀) k) :
    ∃ Q, Stages (jump X) Q ∧ (∀ k, Thin (lim Q) k) ∧ ∀ Z, PiThree T₀ Z → lim Q Z := by
  obtain ⟨U,_,_,u⟩ := d.realize
  obtain ⟨f,q,v⟩ := stageChoice d u
  exact ⟨_,rounded_stage (raiseStages (le_jump _) d) q,rounded_null ad d u q.1 v p,
    fun Z z => rounded_covers z f⟩

theorem strong_section (ad : AD M) (w : _root_.Edge.Weak (jump X) R) (d : Stages X T₀)
    (z : ∀ k, Thin (PiThree T₀) k) (k : N M) :
    Thin (fun V => PiThree T₀ (join R V)) k := by
  obtain ⟨_,a,b,c⟩ := effective_hull ad d z
  exact (weak_section ad w a b k).sub fun _ p => c _ p

theorem ordinary_sections {K L : Real M → M.obj} (ad : AD M)
    (field : DegreeMap K) (v : doubleBound L) (a : imageLaw K P)
    (e : ∀ x y, L x = degree y → J x = K y) :
    OnCone (fun X => ∀ R, Root J P X R → ∀ D, Stages X D → (∀ k, Thin (PiThree D) k) →
      ∀ k, Thin (fun V => PiThree D (join R V)) k) := by
  obtain ⟨B,h⟩ := strong_roots ad field v a e
  exact ⟨B,fun X l R r _ d z => strong_section ad (h X l R r) d z⟩

end Game

end Observation

end Directed
