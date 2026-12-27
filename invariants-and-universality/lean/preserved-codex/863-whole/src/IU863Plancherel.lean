import IU863Expansion
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


variable {F G : Real M → Z M} {T : Real M → Real M} {v : Fn M}
def energy (m : N M) (F : Real M → Z M) := mass m (fun s => F s * F s)
theorem positive_energy (m : N M) (d : ZR F) : 0 ≤ energy m F := by
  have h := massLe m (zrC 0) (d.mul d) (fun a => square _)
  rw [massC] at h; unfold energy; grind

theorem synth_energy (p : Wires m l v T) (d : ZR F) (e : Flat m F) :
    energy l (synth m T F) = volume l * energy m F := by
  unfold energy
  rw [pairing p p d d,← massMul m (d.mul d)]
  apply massEq; intro s
  have i : ZR (fun b => oneAt (Agree b s m) (F b)) :=
    fun _ _ _ u => oneD (agreeD u (RV.const _) (Num.const _)) (d u)
  rw [massEq m (G:=fun t => volume l * oneAt (Agree t s m) (F t)) (by
    intro t; rw [orth_same p]; unfold oneAt; split <;> grind),
    massMul m i,massPoint d e]
  grind

theorem parseval (d : ZR F) (e : Flat m F) :
    energy m (coeff m F) = volume m * energy m F := by
  have h := synth_swap (idWire m).tapeD (coeffR d m) d m m
  rw [massEq m (G:=fun a => volume m * (F a * F a)) (by
    intro a; rw [expand d e]; grind),massMul _ (d.mul d)] at h
  rw [energy,energy, h]
  apply massEq; intro s
  congr 1
  apply massEq; intro a; unfold id; grind

theorem coeff_empty {s : Real M} (e : Empty m s) (d : mass m F = 0) :
    coeff m F s = 0 := by
  unfold coeff; rw [massEq m (G:=F) (by intro a; rw [chi_empty e]; grind),d]
end IU863.Labels.Walsh
end
