import MartinLR.Transfer.Realize

/-! A positive kernel pair satisfies the conditional row equations for
any representatives of its input and output words. -/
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

variable {Z Y : Γ → Real M} {R B : Real M} {p : Fn M}

theorem prefix_match (c : Path (pow n) h w p) (u : pack n R h=w) (v : i≤h) :
    pack n R i = p i := by
  let Q := fun i => pack n R i=p i
  have q : LocalPred M Q := fun i =>
    ((FnV.fixed (pack_in n R)).call i).eq ((FnV.fixed c.defined).call i)
  apply down_ind q (u.trans c.last.symm) _ v
  intro i l a
  apply uniqueIndex (rank_bound (lane i R) n) (c.next i l).1
  exact (add_row _ _ _).symm.trans (a.trans (c.next i l).2)

theorem row_match (c : Path (pow n) h w p) (u : pack n R h=w) (v : i<h) :
    digit (pow n) p i=rank (lane i R) n := by
  unfold digit
  rw [←prefix_match c u (Sle.mpr v),←prefix_match c u (le_of_lt v),add_row,←plus_eq,cut_plus]

def node (h n : N M) (f : Fn M) (B : Real M) (i : N M) :=
  fun j => layer h (pow n) f (S i) (pack n B i*pow n+j)

def held (h n : N M) (f : Fn M) (R B : Real M) (k i : N M) :=
  Cell (sigma (pow n) (node h n f B i))
    (flat (pow n) (pow k) (fun j _ => pow n*node h n f B i j))
    (rank (lane i R) (n+k)) (rank (lane i B) (n+k))

def AtMesh (h n : N M) (f : Fn M) (R B : Real M) (k : N M) :=
  ∀ i, i<h → held h n f R B k i

def Exact (h n : N M) (f : Fn M) (R B : Real M) :=
  ∀ k, AtMesh h n f R B k

theorem lift_fit (d : Inside f) (u : pack (n+k) R h=x) (v : pack (n+k) B h=j)
    (e : Fits h (pow n*pow k) (spread (pow n) (pow k) h f) x j) :
    AtMesh h n f R B k := by
  obtain ⟨p,q,a,b,z⟩ := e
  have c : Path (pow (n+k)) h x p := by rwa [powPlus]
  have l : Path (pow (n+k)) h j q := by rwa [powPlus]
  intro i t
  have r := row_match c u t
  have s := row_match l v t
  rw [powPlus] at r s
  have m := z i t
  rw [r,s,←prefix_match l v (le_of_lt t)] at m
  have w := size (n+k) B i
  have y := rank_bound (lane i B) (n+k)
  rw [powPlus] at w y
  have g := child d (pow_pos _) t w y m
  rw [project] at g
  exact g

theorem lift_scaled (d : Inside f) (u : pack (n+k) R h=x) (v : pack (n+k) B h=j)
    (e : Fits h (pow n*pow k) (multiply (volume (pow k) h)
      (spread (pow n) (pow k) h f)) x j) :
    AtMesh h n f R B k :=
  lift_fit d u v (unscale (spread_in _ _ _ d) (vol_pos (pow_pos _) h) e)

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
