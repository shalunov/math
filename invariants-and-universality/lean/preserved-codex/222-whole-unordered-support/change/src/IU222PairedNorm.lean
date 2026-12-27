import IU222OrthogonalShift
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Expansion
open IU863.Labels.Walsh Lean.Grind.OrderedRing
open IU863.Labels.Walsh (total)
set_option maxHeartbeats 14000000
variable {m l a b : N M} {s t : Real M} {P Q : Real M → Prop}
    {F C : Real M → Z M} {G : N M → Real M → Z M}


def moved (F : Real M → Z M) (a : N M) (s : Real M) := F (shifts a s)
def aggregate (F : Real M → Z M) := total (ev (half M)) (moved F)
theorem movedD (d : ZR F) : Family (moved F) :=
  fun _ _ _ _ i r => d (shiftsD i r)

theorem combine_wave (d : ZR C) (m a : N M) (r : Real M) :
    wave m (forward m C) a r + wave m (returning m C) a r = synth m (shifts a) C r := by
  have q : ZR (fun s => chi m s (shifts a r)) := fun _ _ _ h => chiD (Num.const _) h (RV.const _)
  unfold wave synth
  rw [← massAdd _ (((forwardD m d).atNat _).mul q) (((returningD m d).atNat _).mul q)]
  apply massEq
  intro s
  unfold forward returning oneAt
  split <;> grind

theorem aggregate_wave (d : ZR F) (e : Flat m F) (r : Real M) :
    volume m * aggregate F r =
      total (ev (half M)) (wave m (forward m (coeff m F))) r +
      total (ev (half M)) (wave m (returning m (coeff m F))) r := by
  have c := coeffR d m
  have g := waveD m (forwardD m c)
  have h := waveD m (returningD m c)
  unfold aggregate IU863.Labels.Walsh.total
  rw [← sumAdd _ (g.atReal _) (h.atReal _),← sumMul _ ((movedD d).atReal _)]
  apply sumEq ((ziC _).mul ((movedD d).atReal _)) ((g.atReal _).add (h.atReal _))
  intro j _
  rw [combine_wave c]
  exact (expand d e (shifts j r)).symm

theorem paired_norm (v : Wired m l) (d : ZR F) (e : Flat m F)
    (h : mass m F = 0) :
    volume m * energy l (aggregate F) ≤ 256 * volume l * energy m F := by
  have c := coeffR d m
  obtain ⟨u,w⟩ := wave_energy v c (coeffFlat m F) (fun _ k => coeff_empty k h)
  have q := norm_pair ((waveD m (forwardD m c)).sum (ev (half M)))
    ((waveD m (returningD m c)).sum (ev (half M))) l
  have y : energy l (fun x => volume m * aggregate F x) ≤
      256 * volume l * energy m (coeff m F) := by
    rw [funext (aggregate_wave d e)]
    grind
  have g : ZR (aggregate F) := (movedD d).sum _
  unfold energy at y
  rw [massEq l (G:=fun x => (volume m * volume m) * (aggregate F x * aggregate F x))
    (by intro x; grind),massMul l (g.mul g)] at y
  have f := parseval d e
  unfold energy at f ⊢
  rw [f] at y
  apply cancel_le (vol_pos m)
  grind

end Expansion
end IU222FO.Decode
