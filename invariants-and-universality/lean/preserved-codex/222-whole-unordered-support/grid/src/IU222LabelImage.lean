import IU222ProbeBounds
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

def threshold (n h : N M) := weighted (four M) (weighted n (Decode.square h))

theorem far_estimate (v : 0 < h) (l : 0 < z) (u : StreamD M U) (w : StreamD M W)
    (y : ∀ i, U z i ≤ z) (t : ∀ i, W z i ≤ z)
    (b : weighted (threshold n h) (Decode.square z) < Dist U W z m) :
    2 * num n * dot m (image m (weighted h z) z U) (image m (weighted h z) z W) ≤
      levelNorm m (weighted h z) z m := by
  obtain ⟨_,a,_,_,p⟩ := stream_kernel m (wt_positive v l) (grid_size v z) u w y t
  have q := mul_le_mul_of_nonneg_right (nle.mpr (.inr b)) a
  have g := mul_pos (nltZ.mpr (wt_positive v l)) (nltZ.mpr (wt_positive v l))
  have r := mul_nonneg (show 0 ≤ num (weighted h z)*num (weighted h z) by grind) a
  apply cancel_le g
  have H : num (four M) = 4 := by simp only [four,twice,nadd,n1]; grind
  simp only [nweight,threshold,Decode.square,H] at q p r ⊢
  grind

def label (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (v : Real M) (m h z : N M)
    (r : Real M) (i : N M) :=
  image m (weighted h z) z (traceAt k f G E n T b d r i v)

theorem labelD (y : Chart k f) (G : M.obj) (E : Real M) (n : N M) (t : Indices M T)
    (b d : N M) (v : Real M) (m h z : N M) {r : Γ → Real M} {i : Γ → N M} {s : Γ → Real M}
    (a : RV A r) (w : Num A i) (u : RV A s) :
    ZV A (fun x => label k f G E n T b d v m h z (r x) (i x) (s x)) := by
  have q : FnV A (fun x => traceAt k f G E n T b d (r x) (i x) v z) :=
    profileD y G E n t b d (Num.const _) (Num.norm (V.last _)) w.up a.up (RV.const _)
  exact waveD _ _ q (Num.const _) u

theorem labels (y : Chart k f) (G : M.obj) (E : Real M) (n : N M) (t : Indices M T)
    (b d : N M) (v : Real M) (m h z : N M) (r : Real M) :
    Family (label k f G E n T b d v m h z r) :=
  fun _ _ _ _ i s => labelD y G E n t b d v m h z (RV.const r) i s

theorem bounded (y : Chart k f) (G : M.obj) (E : Real M) (n : N M) (t : Indices M T)
    (b d : N M) (v : Real M) (z : N M) (r : Real M) (i j : N M) :
    traceAt k f G E n T b d r i v z j ≤ z :=
  (rank_spec (domainD y n E) (residualD k) (observeD y (receivedD G t))
    (digitTests (residualD k)) _ z _ _).2

end Switch
end IU222FO.Decode
