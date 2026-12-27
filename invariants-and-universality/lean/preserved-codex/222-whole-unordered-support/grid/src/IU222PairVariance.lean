import IU222PhysicalDefects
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


def recenter (m : N M) (C : Real M → Z M) (r : Real M) :=
  volume m * C r - mass m C

def spread (m : N M) (C : Real M → Z M) :=
  mass m (fun r => mass m (fun s => (C r - C s) * (C r - C s)))

theorem recenterD (c : ZR A₀) (m : N M) : ZR (recenter m A₀) :=
  ((zrC _).mul c).sub (zrC _)

theorem recenter_zero (c : ZR A₀) (m : N M) : mass m (recenter m A₀) = 0 := by
  unfold recenter
  rw [mass_sub _ ((zrC _).mul c) (zrC _),massMul _ c,massC]; grind

theorem affine_energy (c : ZR A₀) (m : N M) (a b : Z M) :
    energy m (fun r => a * A₀ r - b) = a*a * energy m A₀ +
      volume m * (b*b) - (2*a*b) * mass m A₀ := by
  unfold energy
  rw [massEq m (G:=fun r => a*a * (A₀ r * A₀ r) + b*b - (2*a*b) * A₀ r) (fun _ => by grind),
    mass_sub _ (((zrC _).mul (c.mul c)).add (zrC _)) ((zrC _).mul c),
    massAdd _ ((zrC _).mul (c.mul c)) (zrC _),massMul _ (c.mul c),massC,massMul _ c]

theorem spread_eval (c : ZR A₀) (m : N M) :
    spread m A₀ = 2 * (volume m * energy m A₀ - mass m A₀ * mass m A₀) := by
  have q (r : Real M) :
      mass m (fun s => (A₀ r - A₀ s) * (A₀ r - A₀ s)) =
      energy m A₀ + volume m * (A₀ r * A₀ r) - (2 * mass m A₀) * A₀ r := by
    have t := affine_energy c m 1 (A₀ r)
    unfold energy at t
    rw [massEq m (G:=fun s => (1 * A₀ s - A₀ r) * (1 * A₀ s - A₀ r)) (fun _ => by grind),t]
    unfold energy
    grind
  unfold spread
  rw [massEq m q,mass_sub _ ((zrC _).add ((zrC _).mul (c.mul c))) ((zrC _).mul c),
    massAdd _ (zrC _) ((zrC _).mul (c.mul c)),massC,massMul _ (c.mul c),massMul _ c]
  unfold energy
  grind

theorem variance_identity (c : ZR A₀) (m : N M) :
    2 * energy m (recenter m A₀) = volume m * spread m A₀ := by
  unfold recenter
  rw [affine_energy c,spread_eval c]
  grind

theorem center_jump (c : ZR A₀) (y : MapR M F) (m : N M) :
    energy m (jump (recenter m A₀) F) = (volume m * volume m) * energy m (jump A₀ F) := by
  have e : ZR (jump A₀ F) := fun _ _ _ r => (c r).sub (c (y r))
  have d : jump (recenter m A₀) F = fun r => volume m * jump A₀ F r - 0 := by
    funext r; unfold jump recenter; grind
  rw [d,affine_energy e]; grind

end Switch
end IU222FO.Decode
