import Directed.PauseDrive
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

theorem depth_point (X : Real M) (j : N M) : depthAt (pointer X j) = j := by
  simp only [depthAt,pointer,lo_cp,pred_s]

theorem depth_le (j : N M) : depthAt j ≤ j := by
  apply ll _ (lo_le _)
  unfold depthAt
  rcases casesN (lo j) with l|⟨k,l⟩
  · rw [l,pred0]; exact refl _
  rw [l,pred_s]
  exact le_of_lt (next _)

theorem active_point (h : Inside f) (c : accurate (query f X) (report f X) R)
    (i : N M) :
    pointer (prior i (notes f X i)) (depthAt i) = pointer R (depthAt i) ∨ i = 0 := by
  rcases casesN i with l|⟨j,rfl⟩
  · exact .inr l
  left
  have u : rank (prior (S j) (notes f X (S j))) (S j) = rank R (S j) := by
    rw [prior,← drive_history h,hist_s (query_in h X) (report_in h X),hi_cp,hi_cp,
      (c j).2.2]
    exact atom_rank (rank_bound _ _)
  unfold pointer
  rw [agree_rank u (depth_le _)]

theorem spike (h : Inside f) (c : accurate (query f X) (report f X) R) (n : N M) :
    query f X (pointer R n) = tier f (pointer X n) := by
  have w := (active_point h c (pointer R n)).resolve_right fun e =>
    lt0 _ (e ▸ pointer_lt R n)
  rw [query,drive,w,depth_point,ite_eq_left rfl]

theorem queries (h : Inside f) (c : accurate (query f X) (report f X) R) (i : N M) :
    query f X i = 0 ∨ ∃ n, i = pointer R n ∧ query f X i = tier f (pointer X n) := by
  by_cases e : i = pointer (prior i (notes f X i)) (depthAt i)
  · have t := (active_point h c i).resolve_right fun q =>
      lt0 _ ((e.symm.trans q) ▸ pointer_lt (prior i (notes f X i)) (depthAt i))
    have j := e.trans t
    exact .inr ⟨_,j,by rw [j,depth_point]; exact spike h c _⟩
  exact .inl (by rw [query,drive,ite_eq_right e])

end Game

end Observation

end Directed
