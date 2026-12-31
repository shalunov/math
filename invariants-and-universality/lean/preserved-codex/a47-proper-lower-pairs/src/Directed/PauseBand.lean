import Directed.PauseSignal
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

theorem before_point (h : Inside f) (c : accurate (query f X) (report f X) R)
    (p : i ≤ pointer R k) : stakes (report f X) i ≤ tier f (S (horizon k)) := by
  apply le_of_lt
  apply tier_cost h (query_in h X) (report_in h X) (driven h X)
  · intro j v
    rcases queries h c j with e|⟨m,y,z⟩
    · rw [e];exact zle _
    have u : m ≤ k := (total _ _).resolve_right fun q =>
      nlt (ll v p) (y.symm ▸ point_strict R q)
    rw [z]
    exact tier_mono h (point_le X u)
  exact ll p (point_le R (le_of_lt (ltS.mpr (ll (le_of_lt (pointer_lt R k)) (point_le R (refl _))))))

theorem after_point (h : Inside f) (c : accurate (query f X) (report f X) R)
    (p : i < pointer R (S k)) :
    stakes (report f X) i < tier f (S (pointer X k)) := by
  apply tier_cost h (query_in h X) (report_in h X) (driven h X)
  · intro j v
    rcases queries h c j with e|⟨m,y,z⟩
    · rw [e];exact zle _
    have u : m ≤ k := (total _ _).resolve_right fun q =>
      nlt (point_mono R (Sle.mpr q)) (y ▸ llt v p)
    rw [z]
    exact tier_mono h (point_mono X u)
  exact ll (le_of_lt p) (point_le R (Sle.mpr (IU823FO.trans (pointer_lt X k) (next _))))

theorem last_point (R : Real M) (l : pointer R n < i) :
    ∃ k, n ≤ k ∧ pointer R k ≤ i ∧ i < pointer R (S k) := by
  let P := fun j => pointer R j ≤ i
  have v : LocalPred M P := fun j => (pointerD (RV.const R) j).le (Num.const _)
  have e : P 0 := ll (point_mono R (zle n)) (le_of_lt l)
  obtain ⟨k,p,q⟩ := max_index v e ⟨i,fun j z => tll (pointer_lt R _) z⟩
  obtain j|j := total (pointer R (S k)) i
  · exact (q j).elim
  exact ⟨k,(total _ _).resolve_right fun w =>
    nlt (point_mono R (Sle.mpr w)) (IU823FO.trans l j),p,j⟩

end Game

end Observation

end Directed
