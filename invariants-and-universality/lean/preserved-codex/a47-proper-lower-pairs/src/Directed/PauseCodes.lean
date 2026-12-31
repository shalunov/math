import Directed.DualLaw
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

theorem advance_le (h : Inside f) (r : ∀ i, f i ≤ f (S i)) (v : i ≤ j) :
    f i ≤ f j := by
  obtain ⟨k,rfl⟩ := apart v
  apply D.ind (r:=fun k => f i ≤ f (plus i k)) _ _ _ k
  · exact (Num.const _).le ((FnV.fixed h).call ((Num.const _).add (Num.norm (V.root M))))
  · rw [show plus i 0 = i by rw [plus_eq]; grind only]; exact refl _
  intro n a
  rw [ps]
  exact ll a (r _)

theorem strict_advance (h : Inside f) (r : ∀ i, f i < f (S i)) (v : i < j) :
    f i < f j :=
  tll (r _) (advance_le h (fun _ => le_of_lt (r _)) (Sle.mpr v))

def pointer (X : Real M) (n : N M) := cp (S n) (rank X n)
def horizon (n : N M) := cp (S n) (pow n)
def depthAt (j : N M) := pred (lo j)
def pigment (j : N M) := atom (depthAt j) (hi j)

theorem pointerD (u : RV A x) (d : Num A p) :
    Num A (fun z => pointer (x z) (p z)) := d.s.cp (rankD u d)

theorem horizonD (d : Num A p) : Num A (fun z => horizon (p z)) :=
  d.s.cp (stretchD (Num.const 1) d)

theorem pointer_lt (X : Real M) (n : N M) : n < pointer X n := by
  exact Sle.mp (by simpa only [pointer,lo_cp] using lo_le (pointer X n))

theorem rank_prefix (X : Real M) (p : i ≤ j) : rank X i ≤ rank X j :=
  advance_le (f:=rank X) (graph_exists (rankD (RV.const _) (Num.norm (V.root M))))
    (fun n => ll (leP _ _) (rank_interval X n).1) p

theorem point_mono (X : Real M) (p : i ≤ j) : pointer X i ≤ pointer X j :=
  cpMono (Sle.mpr (llt p (next _))) (rank_prefix X p)

theorem point_strict (X : Real M) (p : i < j) : pointer X i < pointer X j := by
  rcases point_mono X (le_of_lt p) with e|v
  · have w := ss.mpr p
    rw [(cp_inj e).1] at w
    exact (ir _ w).elim
  exact v

theorem point_le (X : Real M) (p : i ≤ j) : pointer X i ≤ horizon j :=
  ll (point_mono X p) (cpMono (refl _) (le_of_lt (rank_bound _ _)))

theorem agree_rank (u : rank X j = rank Y j) (p : i ≤ j) : rank X i = rank Y i :=
  rank_agree fun _ h => agreeCyl (by rw [rank_inj u]; exact own _ _) _ (tll h p)

theorem pigment_rank (X : Real M) (p : i ≤ j) :
    rank (pigment (pointer X j)) i = rank X i := by
  simp only [pigment,pointer,depthAt,lo_cp,hi_cp,pred_s]
  exact agree_rank (atom_rank (rank_bound _ _)) p

end Game

end Observation

end Directed
