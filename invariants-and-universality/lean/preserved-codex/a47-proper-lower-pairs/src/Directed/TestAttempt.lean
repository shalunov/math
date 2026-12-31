import Directed.NameAttempt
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

def twoScan (X : Real M) (φ : Real M → Real M) :=
  (∀ {Z₁ : N M → Real M}, LeastPredecessor.Internal.Digits X Z₁ →
      LeastPredecessor.Internal.Digits X (fun i => φ (Z₁ i))) ∧
  ∀ V W n, Agree V W (ev n) → Agree (φ V) (φ W) n

def valAt (T₀ : N M → N M → Real M → Prop) (φ ψ : Real M → Real M)
    (e i z t : N M) (W : Real M) :=
  ∃ w, w < t ∧ ev w ≤ t ∧ firstAnswer (φ W) e i w ∧ T₀ (cp i (hi w)) t W ∧
    (z = 1 → ev (lo (hi w)) ≤ t ∧ Shift.panel (hi w) (ψ W))

theorem valAtL (a : twoScan X φ) (b : twoScan X ψ) (d : Stages X T₀) (e i z t : N M) :
    Local t (valAt T₀ φ ψ e i z t) := by
  rintro V W h ⟨w,l,c,f,g,p⟩
  refine ⟨w,l,c,answer_move (a.2 _ _ _ (h.mono c)) f,d.localAt _ _ _ _ h g,fun s => ?_⟩
  exact ⟨(p s).1,panelL _ _ _ (b.2 _ _ _ (h.mono (p s).1)) (p s).2⟩

theorem valAtG (d : Stages X T₀) {z : N M} (l : t ≤ s) (g : valAt T₀ φ ψ e i z t W) :
    valAt T₀ φ ψ e i z s W := by
  obtain ⟨w,h,r,u,v,b⟩ := g
  exact ⟨w,tll h l,ll r l,u,d.grow _ _ _ l _ v,fun x => ⟨ll (b x).1 l,(b x).2⟩⟩

theorem valAtPC (p : twoScan X φ) (q : twoScan X ψ) (d : Stages X T₀) (z : N M)
    (h : Computes (bit X) a) (g : Computes (bit X) b) (v : Computes (bit X) c)
    (y : Computes (bit X) f) :
    Check (bit X) (fun i => valAt T₀ φ ψ (a i) (b i) z (c i) (sample (f i))) := by
  unfold valAt
  apply checkSome _ v
  have u := Digits.word (y.ap ident.left)
  have r := (ident (o:=bit X)).right.right.left
  exact (Check.le (ident.right.add ident.right) (v.ap ident.left)).both
    ((answerPC (p.1 u) (h.ap ident.left) (g.ap ident.left) ident.right).both
      ((d.check ((g.ap ident.left).pair ident.right.right) (v.ap ident.left) (y.ap ident.left)).both
        (impliesPC (Check.eq (kon z) (kon 1))
          ((Check.le (r.add r) (v.ap ident.left)).both (check_panel (q.1 u) ident.right.right)))))

end Game

end Observation

end Directed
