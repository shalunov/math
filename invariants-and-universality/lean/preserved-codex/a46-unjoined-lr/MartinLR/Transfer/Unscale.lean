import MartinLR.Transfer.MeshSigns

/-! The finite conditional graph depends only on relative cell weights. -/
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

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}


def multiply (k : N M) (f : Fn M) := fun i => k*f i

theorem mul_in (k : N M) (d : Inside f) : Inside (multiply k f) :=
  fnProd (inside_const _) d

theorem block_mul (d : Inside f) (k b w : N M) :
    Grid.block (multiply k f) b w = k*Grid.block f b w :=
  sum_lmul _ (shift_in d _) _

theorem layer_mul (d : Inside f) (k b h i : N M) :
    layer h b (multiply k f) i = multiply k (layer h b f i) :=
  funext fun _ => block_mul d _ _ _

theorem fiber_in (b : N M) (d : Inside f) (j : N M) : Inside (fiber b f j) :=
  Block.Table.row (fiberD b d) j

theorem unscale (u : Inside f) (p : 0<k) (s : Fits h b (multiply k f) x j) :
    Fits h b f x j := by
  obtain ⟨r,q,R,Q,t⟩ := s
  refine ⟨r,q,R,Q,fun i a => ?_⟩
  have e := t i a
  let g := layer h b f (S i)
  have v := layer_in h b u (S i)
  rw [layer_mul u,block_mul v] at e
  apply cancel_cell (fiber_in _ (mul_in k v) _) (fiber_in _ v _) p (Q.next i a).1 _ e
  intro j _
  unfold fiber multiply
  grind

theorem child (d : Inside f) (c : 0<m) (s : i<h)
    (a : w<volume (b*m) i) (l : j<b*m)
    (e : Cell (Grid.block (layer h (b*m) (spread b m h f) (S i)) (b*m) w)
      (fiber (b*m) (layer h (b*m) (spread b m h f) (S i)) w) x j) :
    Cell (Grid.block (layer h b f (S i)) b (shrink b m i w))
      (flat b m (fun r _ => b*layer h b f (S i) (shrink b m i w*b+r))) x j := by
  have p := spread_in b m h d
  rw [layer_step p _ s,layers d (le_of_lt s) a,←layer_step d _ s] at e
  let G := layer h b f (S i)
  have u : Inside (flat b m (fun r _ => b*G (shrink b m i w*b+r))) :=
    graph_exists (flatD (V:=fun _ r _ => b*G (shrink b m i w*b+r)) _ _
      (timesD (Num.const _) ((FnV.fixed (layer_in _ _ d _)).call
        ((Num.const _).add (Num.norm (V.last _)).up))) (Num.norm (V.root M)))
  apply cancel_cell (fiber_in _ (layer_in _ _ p _) _) u (vol_pos c _) l _ e
  intro z c
  obtain ⟨r,l,t,v,rfl⟩ := decompose c
  have y := index_lt a (index_lt l v)
  rw [←size_s] at y
  have cut : IU823FO.cut h i=S (IU823FO.cut h (S i)) := by
    obtain ⟨t,rfl⟩ := apart (Sle.mpr s)
    rw [cut_plus,sp,←ps,cut_plus]
  rw [fiber,layers d (Sle.mpr s) y,step a l v,
    flat_entry (V:=fun r _ => b*G (shrink b m i w*b+r))
      (fun j _ => timesD (Num.const _) ((FnV.fixed (layer_in _ _ d _)).call
        ((Num.const _).add j))) l v,cut,volS]
  unfold G
  grind

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
