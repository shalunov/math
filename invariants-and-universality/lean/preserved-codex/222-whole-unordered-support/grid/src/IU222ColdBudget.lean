import IU222ColdDigits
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

def coldStrain (P : Real M → Prop) (X Y : Real M → Real M) (o d z : N M)
    (B : N M → Real M → N M) (r : Real M) (a j : N M) :=
  oneAt (cold P X Y o d j r) (num (strain P X Y o d a z B j r))

theorem coldStrainD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o d z : N M) (u : Indices M B) (r : Real M) :
    ZII (coldStrain P X Y o d z B r) := by
  intro Γ A a j v k
  let l := gapD (scoreD p x y o d (Num.const z) k v (RV.const r)) (u k (RV.const r))
  exact oneD (coldD p x y o d k (RV.const _)) (ZV.nat (weightedD l l))

theorem cold_word (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (u : Indices M B) (v : four M ≤ z)
    (a₀ : tally (Realized P X Y o d a z B) m r ≤ weighted c (Decode.square z))
    (a₁ : tally (Penalty P X Y o d a z B) m r ≤ weighted q (cubeScale z)) :
    sum m (coldStrain P X Y o d z B r a) ≤ (4*num q + num c)*(num z*num z) := by
  have w : Indices M (strain P X Y o d a z B) := strainD p x y o d a z u
  have f : Indices M (Realized P X Y o d a z B) := spentD x o d a w
  have g : Indices M (Penalty P X Y o d a z B) := reserveD p x y o d a z w
  have F : ZI (fun j => num (Realized P X Y o d a z B j r)) :=
    fun _ _ _ j => ZV.nat (f j (RV.const _))
  have H : ZI (fun j => num (Penalty P X Y o d a z B j r)) :=
    fun _ _ _ j => ZV.nat (g j (RV.const _))
  have G : ZI (coldStrain P X Y o d z B r a) := (coldStrainD p x y o d z u r).row a
  have h := sumLe (n:=m) ((ziC (num z)).mul G)
    (((ziC 4).mul H).add ((ziC (num z)).mul F)) (fun i _ => cold_step p x y o d i a r v B)
  rw [sumAdd _ ((ziC 4).mul H) ((ziC (num z)).mul F),sumMul _ G,sumMul _ H,sumMul _ F] at h
  have l := nle.mpr a₁; rw [tally_cast g,nweight,nCube] at l
  have t := nle.mpr a₀; rw [tally_cast f,nweight,Decode.square,nweight] at t
  have d₀ := mul_le_mul_of_nonneg_left t (nn z)
  have b := nle.mpr v; simp only [four,twice,nadd,n1] at b
  apply cancel_le (show 0 < num z by grind)
  grind

theorem cold_family (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (w : Chart d g) (u : Indices M B) (v : four M ≤ z)
    (a₀ : ∀ i, i < pow d → tally (Realized P X Y o d (g i) z B) m r ≤ weighted c (Decode.square z))
    (a₁ : ∀ i, i < pow d → tally (Penalty P X Y o d (g i) z B) m r ≤ weighted q (cubeScale z)) :
    let F := fun j i => coldStrain P X Y o d z B r (g i) j
    sum m (fun j => sum (pow d) (F j)) ≤ num (pow d)*((4*num q+num c)*(num z*num z)) := by
  intro F
  have D₀ : ZII F := fun _ _ _ _ j i =>
    coldStrainD p x y o d z u r ((FnV.fixed w.1).call i) j
  have D₁ : ZII (fun i j => F j i) := fun _ _ _ _ i j => D₀ j i
  rw [exchange D₀]
  have l := sumLe (D₁.across m) (ziC _) (fun i h => cold_word p x y u v (a₀ i h) (a₁ i h))
  rwa [sumC] at l

end Stopping
end IU222FO.Decode
