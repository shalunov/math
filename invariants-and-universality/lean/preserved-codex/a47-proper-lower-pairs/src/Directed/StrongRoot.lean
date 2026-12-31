import Directed.BankName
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

theorem null_cover (ad : AD M) (p : TLe P X) (d : Stages X T₀)
    (z : ∀ k, Thin (lim T₀) k) :
    ∃ U, Admissible (jump X) U ∧ Cap U 1 1 ∧
      ∀ R, MartinLof P R → lim T₀ R → ∀ V, TLe R (join P V) → OpenAt U 0 V := by
  obtain ⟨f,q,y,b⟩ := choose_rows ad p d z
  have a := atlas_stage p d
  have v := banked_stages (raiseStages (le_jump _) a) q
  obtain ⟨U,_,_,u⟩ := v.realize
  have c := stage_CE v (u 0)
  refine ⟨U,⟨c,bank_name ad a q (u 0) y c⟩,bank_half ad a q.1 y (u 0),?_⟩
  intro R r h V l
  obtain ⟨i,t,g⟩ := b R r h V l
  exact stage_open _ ((u 0 (plus (S i) t) V).mpr
    ⟨i,tll (next _) (leP _ _),a.grow _ _ _ (leQ _ _) _ g⟩)

theorem all_names_weak (ad : AD M) (f : DegreeMap J) (a : imageLaw J P) :
    ∃ C, ∀ Y, TLe C Y → ∀ X, TLe (jump X) Y → TLe P X →
      ∀ R, Root J P Y R → _root_.Edge.Weak X R := by
  obtain ⟨D,g⟩ := rootGraph f P
  obtain ⟨C,w⟩ := reverse_step (ad_choice ad) D (decide_ad ad D)
  refine ⟨C,fun Y y X x p R r T₀ d z h => ?_⟩
  obtain ⟨U,⟨⟨m,c,e⟩,⟨n,s,t⟩⟩,u,v⟩ := null_cover ad p d z
  apply noCover ((imageLaw_iff ad f).mp a) g (Program.three_quarters M)
  refine w Y y _ _ ⟨U,?_,⟨⟨m,Computes.trans x c,e⟩,⟨n,Computes.trans x s,t⟩⟩,refine_cap u⟩
  intro V b
  exact v R r.1 h V ((join_r _ _).trans
    ((degree_eq _ _).mp (r.2.symm.trans ((g _ _).mp b))).1)

/-- A single input cone works for every actual label, program and test. -/
theorem strong_roots {K L : Real M → M.obj} (ad : AD M)
    (field : DegreeMap K) (v : doubleBound L) (a : imageLaw K P)
    (e : ∀ x y, L x = degree y → J x = K y) :
    OnCone (fun X => ∀ R, Root J P X R → _root_.Edge.Weak (jump X) R) := by
  obtain ⟨C,w⟩ := all_names_weak ad field a
  obtain ⟨B,h⟩ := v
  refine ⟨join B (join P C),fun X x R r => ?_⟩
  obtain ⟨Y,s,t⟩ := h X ((join_l _ _).trans x)
  have l := (join_r B _).trans x
  have q := ((join_r P C).trans l).trans (le_jump _)
  exact w Y (q.trans ((le_jump _).trans t)) _ t (((join_l _ _).trans l).trans (le_jump _))
    R ⟨r.1,(e _ _ s).symm.trans r.2⟩

end Game

end Observation

end Directed
