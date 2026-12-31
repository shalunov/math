import Directed.ExactUpper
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

namespace Resolution
open Design Product
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
  {I D₀ : M.obj} {O : Real M} {d : Design M}
set_option maxHeartbeats 1900000
set_option maxRecDepth 4100

open Observation

/-- Edition XV, Proper lower pairs recover exact inverse rectangles.

C is fixed for the decoder and persistent record class. The width-one
clause holds without an observable. For any fixed observable, a single
Borel kernel and positive internal width function work before the
lower parameter Q, the base bound B, the root R and the upper O.
The same bound at B works for all positive precisions at once. -/
theorem proper_lower_pairs {K L : Real M → M.obj} (ad : AD M) (dc : DC M)
    (field : DegreeMap K) (l : DegreeMap L) (v : doubleBound L) (a : imageLaw K P) :
    ∃ J : Real M → M.obj, DegreeMap J ∧ (∀ x y, L x = degree y → J x = K y) ∧
      imageLaw J P ∧ OnCone (readsUpper J) ∧
      ∃ C, High J P C ∧
        (∀ Q, ∃ D, TLe C D ∧ TLe Q D ∧ ∀ B, TLe D B →
          exactUpper J (rootField J P) (fun R _ => R) (fun _ => 1) P C B Q) ∧
        ∀ F, regular F → OnCone (Observation.visible J F) →
          ∃ ν, BorelSampler ν ∧ ∃ w : Fn M, Inside w ∧ (∀ j, 0 < w j) ∧
            ∀ Q, ∃ D, TLe C D ∧ TLe Q D ∧ ∀ B, TLe D B →
              together J F ν w P C B Q := by
  obtain ⟨J,g,e,h,t,z⟩ := ordinary_stable ad field l v a
  obtain ⟨C,_,_,high,_,st,_,_⟩ := z P P
  obtain ⟨J',_,e',_,_,plan⟩ := ordinary_degree_rectangles ad field l v a
  have eq : J' = J := by
    funext X
    obtain ⟨Y,u⟩ := l.2.1 X
    exact (e' X Y u).trans (e X Y u).symm
  subst J'
  refine ⟨J,g,e,h,t,C,high,?_,?_⟩
  · intro Q
    obtain ⟨A₀,b⟩ := (plan Q).2
    refine ⟨join C (join Q A₀),join_l _ _,(join_l _ _).trans (join_r _ _),fun B u => ?_⟩
    have p := (join_l _ _).trans u
    have q := (join_r _ _).trans ((join_r _ _).trans u)
    exact exact_root ad g h high p (fun X i => b X (q.trans i)) (fun X i => st X (p.trans i))
  intro F r o
  obtain ⟨μ,s,_,m,A₂,b⟩ := Game.sampler_domination ad dc field v a g e h high r o
  obtain ⟨f,y,A₁,p⟩ := r
  obtain ⟨ν,d,w,i,u,D,k,c⟩ := uniform_observation ad dc g f s.1 (C:=join A₁ A₂)
    (fun X l => (p _ ((join_l _ _).trans l)).1) (fun X l => b X ((join_r _ _).trans l)) m
  refine ⟨ν,d,w,i,u,fun Q => ?_⟩
  obtain ⟨A₀,b₀⟩ := (plan Q).2
  refine ⟨join C (join Q (join A₀ D)),join_l _ _,(join_l _ _).trans (join_r _ _),fun B j => ?_⟩
  have l₀ := (join_l _ _).trans j
  have l₁ := (join_r _ _).trans ((join_r _ _).trans j)
  have l₂ := (join_l _ _).trans l₁
  have l₃ := (join_r _ _).trans l₁
  have l₄ := (join_l _ _).trans (k.trans l₃)
  have low X (q : TLe B X) := b₀ X (l₂.trans q)
  have st₀ X (q : TLe B X) := st X (l₀.trans q)
  obtain ⟨eq₀,avail⟩ := c B l₃
  exact common_bound (exact_root ad g h high l₀ low st₀) eq₀
    (exact_upper ad g high l₀ f y d.1 i low (fun X q => ⟨st₀ X q,(p X (l₄.trans q)).2⟩) avail)

end Resolution

end Directed
