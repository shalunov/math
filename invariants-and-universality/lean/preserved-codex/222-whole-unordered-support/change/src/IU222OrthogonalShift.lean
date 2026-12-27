import IU222PortEnergy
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


def Wired (m l : N M) :=
  ∀ a, a < ev (half M) → Wires m l (wire a) (shifts a)

theorem orthogonal_shift (d : ZR C)
    (u : ∀ s, IU863.Labels.Walsh.Empty m s → C s = 0) (v : Wired m l)
    (i : a < ev (half M)) (j : b < ev (half M)) (ne : a ≠ b) :
    mass l (fun r => wave m (forward m C) a r * wave m (forward m C) b r) = 0 := by
  have f := forwardD m d
  have z (s : Real M) (h : forward m C a s ≠ 0) :
      ¬IU863.Labels.Walsh.Empty m s ∧ ¬ Returns m s a := by
    unfold forward oneAt at h
    exact ⟨fun e => h (by rw [u s e]; split <;> rfl),fun e => h (ite_eq_right (not_not.mpr e))⟩
  unfold wave
  rw [pairing (v _ i) (v _ j) (f.atNat a) (f.atNat b)]
  rw [massEq m (G:=fun _ => 0) (by
    intro s
    by_cases e : forward m C a s = 0
    · rw [e]; grind
    have h := z s e
    rw [massEq m (G:=fun _ => 0) (by
      intro t
      by_cases y : Returns m t b
      · unfold forward; rw [one_no (not_not.mpr y)]; grind
      by_cases k : IU863.Labels.Walsh.Empty m t
      · unfold forward; rw [one_yes y,u _ k]; grind
      rw [orthogonal (v _ j) (v _ i) (separate (Ne.symm ne) k h.1 y h.2)]
      grind),massC]
    grind),massC]
  grind

theorem wave_energy (v : Wired m l) (d : ZR C) (e : Flat m C)
    (u : ∀ s, IU863.Labels.Walsh.Empty m s → C s = 0) :
    energy l (total (ev (half M)) (wave m (forward m C))) ≤ 64 * (volume l * energy m C) ∧
    energy l (total (ev (half M)) (wave m (returning m C))) ≤ 64 * (volume l * energy m C) := by
  have y : 0 ≤ volume l := by have := vol_pos l; grind
  constructor
  · have f := forwardD m d
    have w := waveD m f
    rw [disjoint_energy w (fun _ _ i j => orthogonal_shift d u v i j)]
    have r := sumLe (n:=ev (half M)) (w.norm l) (ziC (volume l * energy m C)) (by
      intro a i
      unfold wave
      rw [synth_energy (v a i) (f.atNat a) (flat_pair e a).1]
      exact mul_le_mul_of_nonneg_left (forward_bound m a d) y)
    rwa [sumC,nfull] at r
  have f := returningD m d
  have w := waveD m f
  have r := energy64 l w
  rw [sumEq (w.norm l) ((ziC (volume l)).mul (f.norm m)) (by
    intro a i
    exact synth_energy (v _ i) (f.atNat a) (flat_pair e a).2),sumMul _ (f.norm m)] at r
  have := mul_le_mul_of_nonneg_left (returning_sum m (ev (half M)) d) y
  grind

end Expansion
end IU222FO.Decode
