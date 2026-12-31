import Directed.ReportLaw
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
variable {ρ : Real M → Real M → Prop}
variable {φ ψ : Real M → Real M}

def firstAnswer (Y : Real M) (e i w : N M) :=
  out e Y w i (hi w) ∧ ∀ z, z < w → ¬out e Y z i (hi z)

theorem answerPC {Z₁ : N M → Real M} (u : LeastPredecessor.Internal.Digits X Z₁)
    (h : Computes (bit X) a) (t : Computes (bit X) b) (q : Computes (bit X) c) :
    Check (bit X) (fun j => firstAnswer (Z₁ j) (a j) (b j) (c j)) := by
  apply (indexed_out h u q t q.right).both
  apply checkEvery _ q
  exact (indexed_out (h.ap ident.left) (u.pre ident.left) ident.right (t.ap ident.left)
    ident.right.right).neg

theorem answer_move (h : Agree X Y w) (g : firstAnswer X e i w) : firstAnswer Y e i w :=
  ⟨g.1.localize h,fun z u a => g.2 z u (a.localize ((flip h).mono (le_of_lt u)))⟩

theorem first_unique (g : firstAnswer X e i w) (h : firstAnswer X e i t) : w = t := by
  rcases total w t with (l|l)|l
  · exact l
  · exact (h.2 _ l g.1).elim
  exact (g.2 _ l h.1).elim

theorem answer_exists (g : Implements X e f) (i : N M) :
    ∃ w, firstAnswer X e i w ∧ hi w = f i := by
  let L w := out e X w i (hi w)
  have a : Check (bit X) L :=
    indexed_out (kon _) (Digits.fixed (TLe.refl _)) ident (kon _) ident.right
  have t : ∃ w, L w := by
    obtain ⟨u,v,p⟩ := g.gives i
    refine ⟨cp (S u) (f i),u,tll (next _) (cpL _ _),v,?_⟩
    rwa [hi_cp]
  have h := min_spec a.localPred t
  refine ⟨_,h,?_⟩
  obtain ⟨u,_,v,p⟩ := h.1
  exact ((g _ _).mp ⟨u,v,p⟩).symm

theorem answers_total (X : Real M) (e : N M) (h : ∀ i, ∃ w, firstAnswer X e i w) :
    ∃ f, Computes (bit X) f ∧ ∀ i w, firstAnswer X e i w → hi w = f i := by
  obtain ⟨f,a,v⟩ := choose_check (P:=firstAnswer X e)
    (answerPC (Digits.fixed (TLe.refl X)) (kon e) ident.left ident.right) h
  exact ⟨_,a.right,fun i _ u => congrArg hi (first_unique u (v i))⟩

end Game

end Observation

end Directed
