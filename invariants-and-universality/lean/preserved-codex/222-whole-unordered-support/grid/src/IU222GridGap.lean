import IU222PairVariance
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


theorem center_drifts (d p m : N M) (c : ZR A₀) :
    sum (eight M) (fun j => energy m (drift d p (recenter m A₀) j)) =
      (volume m * volume m) * sum (eight M) (fun j => energy m (drift d p A₀ j)) := by
  rw [← sumMul _ ((driftD d p c).norm _)]
  refine sumEq ((driftD d p (recenterD c m)).norm m) ((ziC _).mul ((driftD d p c).norm _)) ?_
  intro j _
  exact center_jump c (F:=gate (plus d j) p)
    (fun _ _ _ r => gateD (Num.const _) (Num.const _) r) m

theorem center_pulses (b m : N M) (c : ZR A₀) :
    sum b (fun j => energy m (pulse (recenter m A₀) j)) =
      (volume m * volume m) * sum b (fun j => energy m (pulse A₀ j)) := by
  rw [← sumMul _ ((pulseD c).norm _)]
  refine sumEq ((pulseD (recenterD c m)).norm m) ((ziC _).mul ((pulseD c).norm _)) ?_
  intro j _
  exact center_jump c (F:=toggleBit j) (fun _ _ _ r => toggleD (Num.const _) r) m

/-- A fixed family indexed by d, at every internal horizon m. -/
theorem pair_gap (u : baseDelay d ≤ m) (c : ZR A₀) (v : Flat m A₀) :
    spread m A₀ ≤ volume m * movement d m A₀ := by
  have r : Flat m (recenter m A₀) := fun r s h => by unfold recenter; rw [v _ _ h]
  have t := gap u (recenterD c m) r (recenter_zero c m)
  rw [variance_identity c,movement,center_drifts d 0 m c,center_drifts d 1 m c,
    center_pulses _ m c] at t
  apply cancel_le (vol_pos m)
  unfold movement
  grind

end Switch
end IU222FO.Decode
