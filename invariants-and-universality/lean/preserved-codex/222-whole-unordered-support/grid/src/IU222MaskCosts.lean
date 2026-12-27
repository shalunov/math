import IU222CoverTally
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

open IU863.Labels.Walsh

def costTable (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (J : N M → Real M → N M) (o d : N M) (g : Fn M) (r : Real M)
    (i : N M) (W : Stream M) (z p j : N M) :=
  if Nonzero d (unword (g p)) then
    traceCost (traceAt k f G E n J o d r i (unword (g p))) W z j (tag 0)
  else 0

theorem costsD (y : Chart k f) (G : M.obj) (E : Real M) (n : N M) (t : Indices M J₀)
    (o : N M) (p : Chart d g) (r : Real M) (i : N M) (w : StreamD M W) (z : N M) :
    ZII (fun a j => num (costTable k f G E n J₀ o d g r i W z a j)) := by
  intro Γ A a j e v
  let l := unwordD ((FnV.fixed p.1).call e)
  have b := gapD (profileD y G E n t o d (Num.const z) v (Num.const i) (RV.const r) l)
    (w (Num.const z) v)
  exact ZV.nat (Num.cond (directionD d l) (weightedD b b) (Num.const _))

theorem costs_cap (y : Chart k f) (t : Indices M J₀) (w : StreamD M W)
    (e : priced k f G E n J₀ o d g r i W j c m z) :
    sum m (fun l => num (costTable k f G E n J₀ o d g r i W z j l)) ≤
      num (weighted c (Decode.square z)) := by
  by_cases x : Nonzero d (unword (g j))
  · simp only [costTable,ite_eq_left x]
    have p := nle.mpr (e x)
    rw [Dist,tally_cast (traceCostD (traceAtD y G E n t o d r i _) w z)] at p
    exact p
  simp only [costTable,ite_eq_right x,n0,sumC]
  have := nn (weighted c (Decode.square z))
  grind

def picked (k : N M) (f : Fn M) (G : M.obj)
    (J : N M → Real M → N M) := observe k f (received G J)

theorem pickedD (y : Chart k f) (G : M.obj)
    (t : Indices M J₀) : SignalD M (picked k f G J₀) :=
  observeD y (receivedD G t)

end Stopping
end IU222FO.Decode
