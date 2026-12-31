import Directed.IndexedPull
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

theorem choose_rows (ad : AD M) (p : TLe P X) (d : Stages X T₀)
    (z : ∀ k, Thin (lim T₀) k) :
    ∃ f : Fn M, Computes (bit (jump X)) f ∧
      (∀ i, _root_.Edge.cheap (atlas P T₀) (f i) (S i)) ∧
      ∀ R, MartinLof P R → lim T₀ R → ∀ V, TLe R (join P V) →
        ∃ i t, atlas P T₀ (f i) t V := by
  let H i n := _root_.Edge.cheap (atlas P T₀) (cp i n) (S i)
  have a : Check (bit (jump X)) (fun i => H (lo i) (hi i)) := by
    apply ((cheapPC (atlas_stage p d)).pre
      (ident.left.succ.pair (ident.left.pair ident.right))).congr
    intro i
    simp only [lo_cp,hi_cp,H]
  obtain ⟨f,q,u⟩ := choose_check (P:=H) a (fun _ => cheap_layers ad p d z _ _)
  refine ⟨_,ident.pair q,u,?_⟩
  intro R r g V l
  obtain ⟨e,b⟩ := program_of_le l
  obtain ⟨k,h⟩ := random_bounded e r
  let i := cp e k
  have s : lim (layer P T₀ i) V := by
    simp only [i,layer,lo_cp,hi_cp]
    exact (through_iff (underCap_stages e k p d)).mpr ⟨R,b,(underCap_iff d).mpr ⟨h,g⟩⟩
  refine ⟨i,?_⟩
  simp only [atlas,lo_cp,hi_cp]
  exact (front_iff (layer_stage p d i)).mp s _

def banked (T₀ : N M → N M → Real M → Prop) (f : Fn M) (_ t : N M) (Y : Real M) :=
  ∃ i, i < t ∧ T₀ (f i) t Y

theorem banked_stages (d : Stages X T₀) (q : Computes (bit X) f) : Stages X (banked T₀ f) := by
  constructor
  · rintro _ _ _ _ g ⟨i,l,h⟩
    exact ⟨i,l,d.localAt _ _ _ _ g h⟩
  · rintro _ _ _ g _ ⟨i,l,h⟩
    exact ⟨i,tll l g,d.grow _ _ _ g _ h⟩
  unfold banked
  apply checkSome _ ident.right.left
  exact d.check (q.ap ident.right) ident.left.right.left ident.left.right.right

theorem row_thin (d : Stages X T₀) (h : _root_.Edge.cheap T₀ i k) :
    Thin (fun Z => ∃ n, T₀ i n Z) (S k) := by
  have s : Stages X (fun _ => T₀ i) := ⟨fun _ => d.localAt _,fun _ => d.grow _,
    d.check (kon _) ident.right.left ident.right.right⟩
  obtain ⟨U,_,_,a⟩ := s.realize
  refine ⟨U,(bound_iff _ _).mpr ?_,fun Z ⟨t,g⟩ => stage_open _ ((a _ _ _).mpr g)⟩
  intro n
  change stretch (size (stage U (S k) n) n) _ ≤ _
  rw [show stage U (S k) n = T₀ i n from funext fun Z => propext (a _ _ Z)]
  exact h n

end Game

end Observation

end Directed
