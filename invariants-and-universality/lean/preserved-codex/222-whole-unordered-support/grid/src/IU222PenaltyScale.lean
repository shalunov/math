import IU222CubicScale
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

def Smooth (W : N M → N M → Real M → N M) :=
  ∀ r j c, 0 < c → ∀ z, weighted (W z j r) c ≤ plus (weighted (W c j r) z) c

theorem guide_smooth (y : Chart k f) (G : M.obj) (E : Real M) (n : N M) (t : Indices M J₀)
    (o d : N M) (L : N M → Real M → N M) (s : Real M) :
    Smooth (guide k f G E n J₀ o d L s) :=
  fun r => (stable_trace y G E n t o d s (selectAt n L (L (label k f r) (residual k r)) s) (tag 1)).2

theorem strain_scale (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d a j : N M) (r : Real M) (e : Smooth W₀) (v : 0 < z) (h : z ≤ c) :
    weighted (strain P X Y o d a z (W₀ z) j r) (Decode.square c) ≤
      plus (weighted (strain P X Y o d a c (W₀ c) j r) (twice (Decode.square z)))
        (weighted (eight M) (Decode.square c)) := by
  have t (k b : N M) (u : 0 < k) :
      weighted (digitScore P X Y o d b j a r) k ≤
        plus (weighted (digitScore P X Y o d k j a r) b) k :=
    grid_cross p x y (digitTests x) _ _ r u b
  have g := grid_gap (t c z (tll v h)) (e r j z v c) (e r j c (tll v h) z) (t z c v) h
  rw [← gap_mul,← gap_mul] at g
  have b : Decode.square _ ≤ _ := ll (rectangle g g) (square_sum _ _)
  rw [square_mul,square_mul,square_twice,twice_add] at b
  rw [mul_twice,eight,four,twice_mul,twice_mul,twice_mul,one_mul]
  exact b

theorem penalty_scale (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d a m : N M) (r : Real M) (u : Bank M W₀) (l : ∀ z i r, W₀ z i r ≤ z)
    (e : Smooth W₀) (v : 0 < z) (h : z ≤ c) :
    weighted (charged P X Y o d a W₀ z m r) (cubeScale c) ≤
      plus (weighted (charged P X Y o d a W₀ c m r) (twice (cubeScale z)))
        (weighted m (weighted (nine M) (weighted (cubeScale c) (Decode.square z)))) := by
  have t : Bank M (fun z => Penalty P X Y o d a z (W₀ z)) := grid_penalty p x y o d a u
  apply tally_scale (Bank.row (W:=fun z => Penalty P X Y o d a z (W₀ z)) t z)
    (Bank.row (W:=fun z => Penalty P X Y o d a z (W₀ z)) t c)
  intro j _
  have A (b) : digitScore P X Y o d b j a r ≤ b := (rank_spec p x y (digitTests x) _ b _ r).2
  exact cubic v h (A z) (A c) (grid_cross p x y (digitTests x) _ _ r v c)
    (strain_le p x y o d a (l z) j r) (strain_scale p x y o d a j r e v h)

end Stopping
end IU222FO.Decode
