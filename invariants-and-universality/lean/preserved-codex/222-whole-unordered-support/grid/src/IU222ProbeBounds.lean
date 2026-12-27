import IU222StreamKernel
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
variable {U W : Stream M} {z : N M}

theorem dot_flip (m : N M) (A B : Real M → Z M) : dot m A B = dot m B A :=
  massEq _ fun _ => by grind

theorem diff_energy (m : N M) (x : ZR A₀) (y : ZR B₀) :
    energy m (fun r => A₀ r - B₀ r) = energy m A₀ + energy m B₀ - 2 * dot m A₀ B₀ := by
  unfold energy dot
  rw [← massAdd _ (x.mul x) (y.mul y),← massMul _ (x.mul y),
    ← mass_sub _ ((x.mul x).add (y.mul y)) ((zrC _).mul (x.mul y))]
  exact massEq _ fun _ => by grind

theorem self_dist (u : StreamD M U) (z m : N M) : num (Dist U U z m) = 0 := by
  have t : Indices M (traceCost U U z) := traceCostD u u z
  refine D.ind (r:=fun m => num (Dist U U z m) = 0) ?_ ?_ ?_ m
  · exact (ZV.nat (tallyD t (Num.norm (V.root _)) (RV.const _))).eq (ZV.const _)
  · rw [Dist,tally_zero t,n0]
  intro m h
  unfold Dist at *
  rw [tally_s t,nadd,h,traceCost,δ_gap,δ]; grind

theorem image_norm (m : N M) (v : 0 < k) (l : z ≤ k) (u : StreamD M U) (y : ∀ i, U z i ≤ z) :
    energy m (image m k z U) = levelNorm m k z m := by
  obtain ⟨_,_,b,c,_⟩ := stream_kernel m v l u u y y
  rw [self_dist u] at c
  have g := mul_pos (nltZ.mpr v) (nltZ.mpr v)
  have A := cancel_le g (a:=levelNorm m k z m) (b:=dot m (image m k z U) (image m k z U))
    (by grind)
  change dot m (image m k z U) (image m k z U) = _
  grind

theorem grid_size (t : 0 < h) (z : N M) : z ≤ weighted h z := by
  have g := wt_monoL z (Sle.mpr t)
  exact ll (.inl (one_mul z).symm) g

theorem near_estimate (v : 0 < h) (l : 0 < z) (u : StreamD M U) (w : StreamD M W)
    (y : ∀ i, U z i ≤ z) (t : ∀ i, W z i ≤ z)
    (b : Dist U W z m ≤ weighted c (Decode.square z)) :
    num h * num h * energy m (fun r => image m (weighted h z) z U r -
      image m (weighted h z) z W r) ≤ 4 * num c * levelNorm m (weighted h z) z m := by
  have x := wt_positive v l
  have a := grid_size v z
  obtain ⟨e,_,_,p,_⟩ := stream_kernel m x a u w y t
  have q := mul_le_mul_of_nonneg_right (nle.mpr b)
    (show 0 ≤ levelNorm m (weighted h z) z m by grind)
  have g := nltZ.mpr l
  rw [n0] at g
  apply cancel_le (mul_pos g g)
  have i : ZR (image m (weighted h z) z U) := waveR _ _ _ (rowI u _)
  have j : ZR (image m (weighted h z) z W) := waveR _ _ _ (rowI w _)
  rw [diff_energy _ i j,
    image_norm m x a u y,image_norm m x a w t]
  rw [nweight] at p
  rw [nweight,Decode.square,nweight] at q
  grind

end Switch
end IU222FO.Decode
