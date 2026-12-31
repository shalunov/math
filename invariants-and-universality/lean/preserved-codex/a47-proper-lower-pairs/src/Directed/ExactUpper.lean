import Directed.ExactArrays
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

def exactUpper (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (w₀ : Fn M) (P C B Q : Real M) :=
  ∃ k, AE (fun R => MartinLof P R ∧ ∀ O, TLe (join k (join P R)) O →
    ∀ j, 0 < j → rectangleAt J F μ w₀ P C B Q R O j)

theorem exact_upper (ad : AD M) (g : DegreeMap J) (h : High J P C)
    (p : TLe C B) (q : Coded F) (f : ∀ x y, degree x = degree y → Same (F x) (F y))
    (s : Sampler μ) (w : Inside w₀)
    (low : ∀ X, TLe B X → ∃ U V, lowerPlan J Q X U V)
    (st : ∀ X, TLe B X → StableLabel J X ∧ StableAt F X)
    (u : Available J F μ w₀ P B) : exactUpper J F μ w₀ P C B Q := by
  obtain ⟨k,y⟩ := exact_diagonal ad g h p q f s w low st u
  exact ⟨k,y.mono fun _ r => ⟨r.1,fun O e j a =>
    exact_array ad g h p r.1 low (r.2 O e j a)⟩⟩

/-- The width-one law does not require a choice of observation field. -/
theorem exact_root (ad : AD M) (g : DegreeMap J) (law : imageLaw J P)
    (h : High J P C) (p : TLe C B)
    (low : ∀ X, TLe B X → ∃ U V, lowerPlan J Q X U V)
    (st : ∀ X, TLe B X → StableLabel J X) :
    exactUpper J (rootField J P) (fun R _ => R) (fun _ => 1) P C B Q :=
  exact_upper ad g h p (root_coded g P) (fun x y e => root_same (g.2.2 x y e) P)
    (fun r _ => r) (inside_const 1) low (fun X l => ⟨st X l,root_stable (st X l) P⟩)
    (root_available ad g law B)

open Observation

/-- One bound and one fair full set witness the width-one theorem,
the maximality equation and every positive observation precision. -/
def together (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (w₀ : Fn M) (P C B Q : Real M) :=
  ∃ k, AE (fun R => MartinLof P R ∧ ∀ O, TLe (join k (join P R)) O →
    rectangleAt J (rootField J P) (fun R _ => R) (fun _ => 1) P C B Q R O 1 ∧
    Same (family J F P B R O) (law (μ R)) ∧
    ∀ j, 0 < j → rectangleAt J F μ w₀ P C B Q R O j)

theorem common_bound
    (r : exactUpper J (rootField J P) (fun R _ => R) (fun _ => 1) P C B Q)
    (v : representsAbove J F μ P B) (t : exactUpper J F μ w₀ P C B Q) :
    together J F μ w₀ P C B Q := by
  obtain ⟨U,u⟩ := r
  obtain ⟨X,p⟩ := v
  obtain ⟨Y,q⟩ := t
  refine ⟨join U (join X Y),(u.both (p.both q)).mono ?_⟩
  rintro R ⟨⟨m,a⟩,b,_,c⟩
  refine ⟨m,fun O h => ?_⟩
  have e := (join_r _ _).trans h
  have f := (join_l _ _).trans h
  have l := (join_r _ _).trans f
  exact ⟨a O (join_le ((join_l _ _).trans f) e) 1 (ltS.mpr (zle _)),
    b O (join_le ((join_l _ _).trans l) e),c O (join_le ((join_r _ _).trans l) e)⟩

end Resolution

end Directed
