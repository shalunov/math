import IU222GridTransfer
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y F : Real M → Real M}


open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 12000000
variable {m c h : N M} {A₀ B₀ : Real M → Z M}


open Directions
variable {B D : N M → Real M → Z M} {H R : Z M} {z : N M}
local notation "Σₜ" => IU863.Labels.Walsh.total


variable {B₀₀ : Real M → Real M → Z M} {l : N M}


def cap (n : N M) (H : Z M) := 4 * num n * num n * H

theorem norm_pos (m : N M) (w : 0 < h) (l : 0 < z) :
    0 < levelNorm m (weighted h z) z m := by
  let W : Stream M := fun _ => datum M
  have v : StreamD M W := fun _ _ => Num.const _
  exact (stream_kernel m (wt_positive w l) (grid_size w z) v v
    (fun _ => zle z) (fun _ => zle z)).1

theorem cap_pos (n : N M) (w : 0 < H) : 0 ≤ cap n H :=
  mul_nonneg (mul_nonneg (mul_nonneg (by grind) (nn _)) (nn _)) (by grind)

theorem image_bound (y : Chart k f) (G : M.obj) (E : Real M)
    (t : Indices M T) (v : 0 < n) (b d : N M) (u : Real M) (m : N M) (w : 0 < h) (l : 0 < z)
    (r s : Real M) :
    delta m (composite k f G E n T b d u m h z) r s ≤ cap n (levelNorm m (weighted h z) z m) := by
  let B := label k f G E n T b d u m h z
  let J := levelNorm m (weighted h z) z m
  have a (r) : Family (B r) := labels y G E n t b d u m h z r
  have q (r) : energy m (Σₜ n (B r)) ≤ num n * num n * J := by
    have g : ∀ i, i < n → 1 * energy m (B r i) ≤ J := by
      intro i _
      have x : energy m (B r i) = J := image_norm m (wt_positive w l) (grid_size w z)
        (traceAtD y G E n t b d r i u) (bounded y G E n t b d u z r i)
      grind
    have := energy_bound m v (a r) (by grind) g
    grind
  have R := (a r).sum n
  have S := (a s).sum n
  have x := massLe m ((R.sub S).mul (R.sub S)) ((zrC 2).mul ((R.mul R).add (S.mul S)))
    (fun p => by
      have := IU863.Labels.Walsh.square (Σₜ n (B r) p + Σₜ n (B s) p)
      grind)
  rw [massMul _ ((R.mul R).add (S.mul S)),massAdd _ (R.mul R) (S.mul S)] at x
  have p := q r
  have j := q s
  change energy m (fun p => Σₜ n (B r) p - Σₜ n (B s) p) ≤ cap n J
  unfold energy cap at *
  grind

def Enough (d n k : N M) := 128 * weightCount d * num n * num n < volume k

theorem enough (d n : N M) : ∃ k, Enough d n k := by
  let a := 128 * weightCount d * num n * num n
  have q := nn (baseDelay d)
  have w : 0 ≤ weightCount d := by unfold weightCount; grind
  have t : 0 ≤ a := mul_nonneg (mul_nonneg (mul_nonneg (by grind) w) (nn _)) (nn _)
  obtain ⟨k,e⟩ := reprN t
  refine ⟨k,?_⟩
  change a < num (pow k)
  rw [e]
  exact nltZ.mpr (pow_high k)

end Switch
end IU222FO.Decode
