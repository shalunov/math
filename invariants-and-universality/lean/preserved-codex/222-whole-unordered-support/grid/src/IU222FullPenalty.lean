import IU222PenaltyScale
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


open Directions
variable {G : M.obj} {x C E u v : Real M} {f g : Fn M}
    {J₀ L T₀ U₀ V₀ : N M → Real M → N M} {W : Stream M} {h : N M}

open IU863.Labels.Walsh Lean.Grind.OrderedRing
open Switch (nweight)
set_option maxHeartbeats 9000000
variable {W₀ : N M → N M → Real M → N M}

def FiniteCubic (W : N M → N M → Real M → N M) (r : Real M) :=
  ∃ q, ∀ m z, m < z → W z m r ≤ weighted q (cubeScale z)

theorem upgrade (v : m < z) (w : z ≤ c) (g : b < weighted q (cubeScale c))
    (t : weighted a (cubeScale c) ≤
      plus (weighted b (twice (cubeScale z)))
        (weighted m (weighted (nine M) (weighted (cubeScale c) (Decode.square z))))) :
    a ≤ weighted (plus (twice q) (nine M)) (cubeScale z) := by
  have p : 0 < c := tll (llt (zle _) v) w
  have b₀ := ll t (sum_mono (wt_monoL _ (.inr g))
    (wt_monoL (weighted (nine M) (weighted (cubeScale c) (Decode.square z))) (.inr v)))
  apply cancel_right (wt_positive p (wt_positive p p))
  have k := nle.mpr b₀
  apply nle.mp
  simp only [nweight,nadd,nCube,twice,Decode.square] at k ⊢
  grind

theorem all_depth_penalty (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d a : N M) (u : Bank M W₀) (l : ∀ z i r, W₀ z i r ≤ z) (e : Smooth W₀)
    (w : CoBound (charged P X Y o d a W₀) r) :
    FiniteCubic (charged P X Y o d a W₀) r := by
  obtain ⟨q,v⟩ := w
  refine ⟨plus (twice q) (nine M),fun m z h => ?_⟩
  obtain ⟨c,y₀,w⟩ := v m z
  exact upgrade h y₀ w (penalty_scale p x y o d a m r u l e (llt (zle _) h) y₀)

def Paid (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (J : N M → Real M → N M) (o d : N M) (L : N M → Real M → N M) (s r : Real M) :=
  Penalized k f G E n J o d L s r ∧
  ∀ i, i < n → ∀ a, Level d a → FiniteCubic (due k f G E n J o d L s a) (install (f i) r)

theorem paid_at (y : Chart k f) (l : n ≤ pow k) (t : Indices M J₀) (p : Chart d g)
    (e : Indices M L) (u : Safe E r) (v : Switch.tracked k f G E n J₀ o d L s r)
    (w : ∀ i, i < n → reliable k f G E n J₀ o d L s (install (f i) r)) :
    Paid k f G E n J₀ o d L s r := by
  have j := pay y l t p e u v w
  exact ⟨j,fun i h a q => all_depth_penalty (domainD y n E) (residualD k) (pickedD y G t)
    o d a (guideD y G E n t o d e s) (guide_range y G E n t o d L s)
    (guide_smooth y G E n t o d L s) (j.2 i h a q).2⟩

end Stopping
end IU222FO.Decode
