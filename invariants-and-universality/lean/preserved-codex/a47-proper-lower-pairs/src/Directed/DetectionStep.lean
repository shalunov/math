import Directed.DetectionGain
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

theorem detection_step (p : Region M E₁) (q : Region M E₂) (a : Local n E₁) (b : Local m E₂)
    (e : atleast E₁ n (S (S (S k))) i) (z : ¬Thin E k)
    (h : Thin (meet E E₁) (S (S k)))
    (l : Thin (lessPart E E₂) (S (S k)))
    (v : Thin (lessPart E₁ E₂) (S (S (S k)))) : atleast E₂ m (S (S (S k))) (S i) := by
  apply byContradiction
  intro r
  have t := (atleast_move p a m).mpr e
  have u := mt (atleast_move (i:=S i) (k:=S (S (S k))) q b n).mp r
  rw [comm m n] at u
  have c := gain_thin p q (a.upward (leP _ _)) (b.upward (leQ _ _)) t u v
  apply z
  apply ((h.either l).either (c.either c)).sub
  intro X x
  by_cases j : E₁ X
  · exact .inl (.inl ⟨x,j⟩)
  by_cases y : E₂ X
  · exact .inr (.inl ⟨y,j⟩)
  exact .inl (.inr ⟨x,y⟩)

def recurs (L : N M → Real M → Prop) (Z : Real M) := ∀ j, ∃ i, j < i ∧ L i Z

theorem recursR (d : ChoiceDef M L) : Region M (recurs L) := by
  intro Γ A _ x
  apply IU823FO.D.allN
  apply IU823FO.D.exN
  let i := Num.norm (IU823FO.V.last A.up)
  exact ((Num.norm (IU823FO.V.last A)).up.lt i).and (d i x.up.up)

theorem recur_tail (ad : AD M) (d : ChoiceDef M L) (k : N M) :
    ∃ n, Thin (lessPart (L n) (recurs L)) k := by
  let P j x := recurs L x ∨ ∀ i, j < i → ¬L i x
  have a : ChoiceDef M P := by
    intro Γ A _ _ t x
    apply (recursR d x).or
    apply IU823FO.D.allN
    let i := Num.norm (IU823FO.V.last A)
    exact (t.up.lt i).imp (d i x.up).neg
  have m : nested P := fun h _ (g : _ ∨ _) => g.imp id fun y i b => y i (llt h b)
  have t (X) : ∃ n, P n X := by
    by_cases h : recurs L X
    · exact ⟨0,.inl h⟩
    obtain ⟨j,v⟩ := Classical.not_forall.mp h
    exact ⟨j,.inr fun i l e => v ⟨i,l,e⟩⟩
  obtain ⟨n,b⟩ := eventual_all ad a m t k
  exact ⟨S n,b.sub fun _ h g => g.elim h.2 fun v => v _ (next _) h.1⟩

end Game

end Observation

end Directed
