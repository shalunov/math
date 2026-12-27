import IU222ForecastIntegral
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

open Likelihood

def adj (n z a t : N M) :=
  if twice a ≤ Decode.square z then
    weighted (weighted n (IU823FO.cut (Decode.square z) a)) t
  else cubeScale z

theorem adjD {n z a t : Γ → N M} (h : Num A n) (v : Num A z) (k : Num A a) (u : Num A t) :
    Num A (fun i => adj (n i) (z i) (a i) (t i)) :=
  Num.cond ((k.add k).le (weightedD v v))
    (weightedD (weightedD h ((weightedD v v).cut k)) u) (weightedD v (weightedD v v))

theorem adj_bound (v : 0 < n) (a : N M) (l : i ≤ z) :
    adj n z a i ≤ weighted n (cubeScale z) := by
  unfold adj
  split
  · next u =>
      rw [wt_assoc,cubeScale,wt_comm z]
      exact wt_monoR n (ll (wt_monoL _ (rest_le (ll (leP _ _) u))) (wt_monoR _ l))
  exact ll (.inl (one_mul _).symm) (wt_monoL _ (Sle.mpr v))

theorem discount_bound (c : N M) (w : twice a ≤ Decode.square z)
    (u : weighted n i ≤ plus (Decode.square z) a) :
    weighted (weighted c (weighted n (IU823FO.cut (Decode.square z) a))) i ≤
      weighted z (weighted (cubeScale z) c) := by
  have t := congrArg num (rest (show a ≤ Decode.square z from ll (leP _ _) w))
  rw [nadd,Decode.square,nweight] at t
  have e := mul_le_mul_of_nonneg_left (nle.mpr u) (nn (IU823FO.cut (Decode.square z) a))
  rw [nweight,nadd,Decode.square,nweight] at e
  have f := congrArg (fun v => v * (num z * num z + num a)) t
  have k := IU863.Labels.Walsh.square (num a)
  have s : num (IU823FO.cut (Decode.square z) a) * (num n * num i) ≤
      num z * (num z * (num z * num z)) := by unfold Decode.square at *; grind
  have r := mul_le_mul_of_nonneg_left s (nn c)
  apply nle.mp; simp only [nweight,nCube]; grind

theorem risk_same (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (w : Chart d g)
    (e : ∀ i, i < pow d → page P X Y o d g z j i s = page P X Y o d g z j i r) :
    risk P X Y o d g z j s = risk P X Y o d g z j r := by
  let F := errorAt (page P X Y o d g z j) (pow d) z
  have v : Indices M F := errorD (pageD p x y o w z j) _ _
  have h := tally_agrees v (H:=fun i _ => F i r) (fun i _ => v i (RV.const _))
    (n:=pow d) (r:=s) (fun i l => by unfold F errorAt; rw [e _ l])
  exact congrArg (fun t => plus t (twice (weighted (pow d) z))) h

theorem unscale {R S₀ : Fn M} (l : 0 < z)
    (e : Under (timesCost z R) (timesCost z S₀)) : Under R S₀ := by
  obtain ⟨c,h⟩ := e
  refine ⟨c,fun i => cancel_weight l ?_⟩
  rw [wt_add]
  exact ll (h i) (monoR _ (ll (.inl (one_mul _).symm) (wt_monoL _ (Sle.mpr l))))

end Stopping
end IU222FO.Decode
