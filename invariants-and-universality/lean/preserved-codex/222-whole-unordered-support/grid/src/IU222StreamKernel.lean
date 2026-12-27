import IU222Attenuation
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

def datum (M : Model.{u}) : Fn M := fun _ => 0
theorem datumI (M : Model.{u}) : Inside (datum M) := graph_exists (Num.const _)
theorem rowI (u : StreamD M U) (z : N M) : Inside (U z) :=
  graph_exists (u (Num.const _) (Num.norm (V.root _)))

def levelNorm (m k z : N M) := kernel m k z (datum M) (datum M)
def image (m k z : N M) (U : Stream M) := wave k z (U z) m

theorem attenuation (v : 0 < k) (l : z ≤ k) (u : StreamD M U) (w : StreamD M W)
    (y : ∀ i, U z i ≤ z) (t : ∀ i, W z i ≤ z) (e : i ≤ m) :
    Attenuates (num k * num k) (num (Dist U W z i))
      (kernel m k z (U z) (W z) i) (levelNorm m k z i) := by
  have g : Indices M (traceCost U W z) := traceCostD u w z
  have I := rowI u z
  have J := rowI w z
  have A := datumI M
  refine D.ind (r:=fun i => i ≤ m → Attenuates (num k * num k) (num (Dist U W z i))
      (kernel m k z (U z) (W z) i) (levelNorm m k z i)) ?_ ?_ ?_ i e
  · let x := Num.norm (V.root M)
    exact (x.le (Num.const _)).imp (attD (ZV.const _) (ZV.nat (tallyD g x (RV.const _)))
      (kernelD m k z I J x) (kernelD m k z A A x))
  · intro _
    rw [Dist,tally_zero g,n0,kernel0 _ _ _ I J,levelNorm,kernel0 _ _ _ A A]
    have := vol_pos m
    unfold Attenuates
    grind
  intro j p r
  have a := p (ll (.inr (next _)) r)
  have d := Sle.mp r
  have x := kernelS z I J (ll (y j) l) (ll (t j) l) d
  have B := kernelS z A A (zle k) (zle k) d
  rw [chord_unit k (a:=datum M j) (zle z)] at B
  have h := chord_estimate (y j) (t j) l
  have R := radius_pos v z
  rw [Dist,tally_s g,nadd,traceCost,δ_gap]
  exact att_step a (IU863.Labels.Walsh.square _) (chord_pos z (ll (y j) l) (ll (t j) l))
    (mul_pos R R) (chord_le k (y j) (t j)) (δ_pos _ _) x B h.1 h.2

theorem stream_kernel (m : N M) (v : 0 < k) (l : z ≤ k) (u : StreamD M U) (w : StreamD M W)
    (y : ∀ i, U z i ≤ z) (t : ∀ i, W z i ≤ z) :
    Attenuates (num k * num k) (num (Dist U W z m))
      (dot m (image m k z U) (image m k z W)) (levelNorm m k z m) :=
  attenuation v l u w y t (refl _)

end Switch
end IU222FO.Decode
