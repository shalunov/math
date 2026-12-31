import Directed.PauseBand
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

def freeAt (H : M.obj) (f : Fn M) (X Y : Real M) (n : N M) :=
  ∃ R, accurate (query f X) (report f X) R ∧
    ¬(expiry H Y n ≤ threshold f n ∨ collision H (stakes (report f X)) Y n R)

theorem pinned_tier (h : Inside f) (p : freeAt H f X Y n) :
    ∃ k, S n ≤ k ∧ tier f (pointer X k) ≤ expiry H Y n ∧
      expiry H Y n < tier f (S (pointer X k)) := by
  obtain ⟨R,c,t⟩ := p
  let b := stakes (report f X)
  let i := turn b (expiry H Y n)
  have d : Inside b := (stakesD (FnV.fixed (A:=base M) (report_in h X))).internal M.empty
  obtain ⟨u,v⟩ := turn_spec d (fun j => (c j).1) (expiry H Y n)
  have g : pointer R (S n) < i := by
    rcases total i (pointer R (S n)) with e|e
    · exact (t (.inl (ll u (before_point h c e)))).elim
    exact e
  obtain ⟨k,l,w,r⟩ := last_point R g
  have z : pointer R k < i := by
    rcases w with w|w
    · apply False.elim
      apply t
      right
      change rank R (S n) = rank (pigment i) (S n)
      rw [← w,pigment_rank R l]
    exact w
  have a := (c (pointer R k)).2.1
  rw [spike h c k] at a
  exact ⟨k,l,ll a (le_of_lt (v _ z)),llt u (after_point h c r)⟩

theorem pin_prefix (h : Inside f) (p : freeAt H f X Y n) (q : freeAt H f Z Y n) :
    rank X (S n) = rank Z (S n) := by
  obtain ⟨i,l,u,v⟩ := pinned_tier h p
  obtain ⟨j,_,a,b⟩ := pinned_tier h q
  obtain ⟨t,e⟩ := cp_inj (tier_distinct h u v a b)
  have z : i = j := by simpa using congrArg (@pred M) t
  subst j
  exact agree_rank e l

theorem pin_price (h : Inside f) (H : M.obj) (Y : Real M) (n : N M) :
    Thin (fun X => freeAt H f X Y n) (S n) := by
  by_cases w : ∃ X, freeAt H f X Y n
  · obtain ⟨X,t⟩ := w
    exact (rank_thin X _).sub fun _ q => pin_prefix h q t
  exact (rank_thin Y _).sub fun x p => (w ⟨x,p⟩).elim

end Game

end Observation

end Directed
