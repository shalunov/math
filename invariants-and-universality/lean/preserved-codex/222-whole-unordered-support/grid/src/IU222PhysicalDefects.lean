import IU222Toggles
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


def jump (C : Real M → Z M) (F : Real M → Real M) (r : Real M) :=
  C r - C (F r)

def drift (d p : N M) (C : Real M → Z M) (j : N M) := jump C (gate (plus d j) p)
def pulse (C : Real M → Z M) (i : N M) := jump C (toggleBit i)

theorem driftD (d p : N M) (c : ZR A₀) : Family (drift d p A₀) :=
  fun _ _ _ _ i r => (c r).sub (c (gateD ((Num.const d).add i) (Num.const p) r))

theorem pulseD (c : ZR A₀) : Family (pulse A₀) :=
  fun _ _ _ _ i r => (c r).sub (c (toggleD i r))

theorem drift_norm (d p j : N M) (c : ZR A₀) (v : Flat m A₀) :
    energy m (warp d p m (coeff m A₀) j) = volume m * energy m (drift d p A₀ j) := by
  have u : Flat m (drift d p A₀ j) := fun r s h => by
    unfold drift jump; rw [v _ _ h,v _ _ (gate_agree _ _ h)]
  have t : ZR (fun r => A₀ (gate (plus d j) p r)) := fun _ _ _ r => c (gateD (Num.const _) (Num.const _) r)
  rw [← parseval ((driftD d p c).atNat j) u]
  exact congrArg (energy m) (funext fun s => by
    unfold warp drift jump
    rw [coeff_sub c t,gate_coeff c v])

theorem pulse_norm (l : i < m) (c : ZR A₀) (v : Flat m A₀) :
    energy m (low (coeff m A₀) i) = volume m * energy m (pulse A₀ i) := by
  have u : Flat m (pulse A₀ i) := fun r s h => by
    unfold pulse jump; rw [v _ _ h,v _ _ (toggle_flat _ _ _ h)]
  have t : ZR (fun r => A₀ (toggleBit i r)) := fun _ _ _ r => c (toggleD (Num.const _) r)
  rw [← parseval ((pulseD c).atNat i) u]
  exact congrArg (energy m) (funext fun s => by
    unfold low pulse jump
    rw [coeff_sub c t,flip_coeff c v l]
    by_cases q : bit s i = 1
    · rw [one_yes q,ite_eq_left q]; grind
    rw [one_no q,ite_eq_right q]; grind)

theorem drift_budget (d p : N M) (c : ZR A₀) (v : Flat m A₀) :
    budget d p m (coeff m A₀) =
      volume m * sum (eight M) (fun j => energy m (drift d p A₀ j)) := by
  unfold budget
  rw [← sumMul _ ((driftD d p c).norm _)]
  exact sumEq ((warpD d p m (coeffR c m)).norm _) ((ziC _).mul ((driftD d p c).norm _))
    (fun j _ => drift_norm d p j c v)

theorem pulse_budget (h : b ≤ m) (c : ZR A₀) (v : Flat m A₀) :
    sum b (fun i => energy m (low (coeff m A₀) i)) =
      volume m * sum b (fun i => energy m (pulse A₀ i)) := by
  rw [← sumMul _ ((pulseD c).norm _)]
  exact sumEq ((lowD (coeffR c m)).norm _) ((ziC _).mul ((pulseD c).norm _))
    (fun _ l => pulse_norm (tll l h) c v)

def movement (d m : N M) (C : Real M → Z M) :=
  sum (eight M) (fun j => energy m (drift d 0 C j)) +
  sum (eight M) (fun j => energy m (drift d 1 C j)) +
  4 * sum (baseDelay d) (fun i => energy m (pulse C i))

theorem gap (u : baseDelay d ≤ m) (c : ZR A₀) (v : Flat m A₀) (z : mass m A₀ = 0) :
    2 * energy m A₀ ≤ movement d m A₀ := by
  have q := dual_bound d (coeffR c m) (coeffFlat m A₀) (fun _ e => coeff_empty e z)
  rw [parseval c v,drift_budget d 0 c v,drift_budget d 1 c v,pulse_budget u c v] at q
  apply cancel_le (vol_pos m)
  unfold movement
  grind

end Switch
end IU222FO.Decode
