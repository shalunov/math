import IU222ColdBudget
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

def risk (P : Real M → Prop) (X Y : Real M → Real M) (o d : N M) (g : Fn M)
    (z j : N M) (r : Real M) :=
  fineCost (page P X Y o d g z j) (pow d) z r

def booked (P : Real M → Prop) (X Y : Real M → Real M) (o d : N M) (g : Fn M)
    (z j : N M) (r : Real M) :=
  if cold P X Y o d j r then risk P X Y o d g z j r else 0

theorem riskD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o : N M) (w : Chart d g) : Bank M (risk P X Y o d g) := by
  have f : Bundle M (fun z j => errorAt (page P X Y o d g z j) (pow d) z) := by
    intro Γ A z j i r a b c l
    let h := gapD (weightedD (Num.const (pow d)) (scoreD p x y o d a b ((FnV.fixed w.1).call c) l)) a
    exact weightedD h h
  intro Γ A z j r a b l
  let u := weightedD (Num.const (pow d)) a
  exact (f.sum a b (Num.const _) l).add (u.add u)

theorem bookedD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (o : N M) (w : Chart d g) : Bank M (booked P X Y o d g) :=
  fun z j r => Num.cond (coldD p x y o d j r) (riskD p x y o w z j r) (Num.const _)

theorem risk_bound (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (w : Chart d g) (u : Indices M B) (v : B j r ≤ z)
    (e : normalized P X Y o d g z j r) :
    num (booked P X Y o d g z j r) ≤
      num (Decode.square (pow d)) * sum (pow d) (fun i => coldStrain P X Y o d z B r (g i) j) +
      2 * num (plus (cubeScale (pow d)) (pow d)) * num z := by
  unfold booked
  by_cases a : cold P X Y o d j r
  · let F := page P X Y o d g z j
    have t : Indices M F := pageD p x y o w z j
    have h := nle.mpr (centered_bound t r e.1 e.2 v)
    have s : tally (errorAt F 1 (B j r)) (pow d) r =
        tally (fun i s => strain P X Y o d (g i) z B j s) (pow d) r := by
      unfold tally errorAt F page strain
      simp only [one_mul]
    have l : Indices M (fun i s => strain P X Y o d (g i) z B j s) :=
      fun i r => bundle_strain p x y o d (W:=fun _ => B) (fun _ a b => u a b)
        ((FnV.fixed w.1).call i) (Num.const _) (Num.const _) r
    rw [s,nadd,nweight,tally_cast (B:=fun i s => strain P X Y o d (g i) z B j s) l] at h
    simp only [ite_eq_left a,risk,fineCost,coldStrain,one_yes a,nweight,twice,nadd] at h ⊢
    unfold F at h
    grind
  simp only [ite_eq_right a,n0,coldStrain,one_no a,sumC]
  have := mul_nonneg (nn (plus (cubeScale (pow d)) (pow d))) (nn z)
  grind

end Stopping
end IU222FO.Decode
