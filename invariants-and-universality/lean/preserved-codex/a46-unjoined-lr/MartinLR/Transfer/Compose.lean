import MartinLR.Transfer.FiberStep

/-! The conditional denominator cancels exactly on extension. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

theorem flatten_sum {a b : Fn M} (d : Inside a) (u : Inside b)
    (p : ∀ i, i<n → Grid.block a m i = b i) :
    sigma (n*m) a = sigma n b := by
  rw [←sum_blocks d]
  exact sigma_eq (block_in d _) u p

theorem inner (a : Inside f) (d : Inside g)
    (q : ∀ i, i<m → f (j*m+i)=c*g i) :
    Grid.block f m j = c*sigma m g := by
  rw [←sum_lmul _ d]
  have r : Inside (fun i => f (j*m+i)) :=
    graph_exists ((FnV.fixed a).call ((Num.const _).add (Num.norm (V.root M))))
  exact sigma_eq r (fnProd (inside_const _) d) q

theorem compose (p : Law n k T (Grid.block f m) H) (e : Inside g) (d : Inside f)
    (a : 0<l) (clear : ∀ j, j<n → g j*Grid.block f m j=l) :
    Law (n*m) (k*l) T f (extend H g f n m) := by
  have h : Block.Table H := p.defined
  have u : Block.Table (extend H g f n m) := defined h e d n m
  refine ⟨mul_pos p.pos a,u,?_,?_⟩
  · intro x b
    obtain ⟨i,w,r,z,rfl⟩ := decompose b
    rw [show k*l*T=(k*T)*l by grind,←p.rows _ w,←sum_rmul (h.row i)]
    apply flatten_sum (u.row _) (fnProd (h.row _) (inside_const _))
    intro j v
    have q : Inside (move m f j r) := graph_exists
      (moveD m d (Num.const _) (Num.const _) (Num.norm (V.root M)))
    rw [inner (c:=H i j*g j) (u.row _) q (fun _ s => entry h e d w z v s),
      move_row d j z,show H i j*g j*Grid.block f m j=H i j*(g j*Grid.block f m j) by grind,
      clear j v]
  intro y b
  obtain ⟨j,w,s,z,rfl⟩ := decompose b
  have u' : Inside (fun i => extend H g f n m i (j*m+s)) := graph_exists
    (u (Num.norm (V.root M)) (Num.const _))
  have t : Inside (fun i => H i j) := graph_exists (h (Num.norm (V.root M)) (Num.const _))
  have s' : Inside (fun r => move m f j r s) :=
    graph_exists (moveD m d (Num.const _) (Num.norm (V.root M)) (Num.const _))
  have z' : sigma (n*m) (fun i => extend H g f n m i (j*m+s)) =
      sigma n (fun i => H i j * (g j*(m*f (j*m+s)))) := by
    apply flatten_sum u' (fnProd t (inside_const _))
    intro i v
    rw [inner (c:=H i j*g j) u' s' (fun _ b => entry h e d v b w z),
      move_col d j z]
    grind
  rw [z',sum_rmul t,p.cols j w,
    show k*n*Grid.block f m j*(g j*(m*f (j*m+s))) =
      k*(g j*Grid.block f m j)*(n*m)*f (j*m+s) by grind,clear j w]

theorem support (h : Block.Table H) (e : Inside g) (d : Inside f)
    (a : i<n) (b : r<m) (c : j<n) (z : s<m)
    (t : 0 < extend H g f n m (i*m+r) (j*m+s)) :
    0 < H i j ∧ Cell (Grid.block f m j) (fiber m f j) r s := by
  rw [entry h e d a b c z] at t
  constructor
  · rcases zle (H i j) with p|p
    · rw [←p,←mul_eq,←mul_eq,times0,times0] at t
      exact (lt0 _ t).elim
    exact p
  apply Overlap.support (Block.Table.row (fiberD m d) j)
  rcases zle (move m f j r s) with p|p
  · rw [←p,←mul_eq,times_zero] at t
    exact (lt0 _ t).elim
  exact p

end Kernel
end CDF
end MartinLR.Transfer

