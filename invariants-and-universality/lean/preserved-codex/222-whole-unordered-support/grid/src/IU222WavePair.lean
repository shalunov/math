import IU222Wave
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


def kernel (m k n : N M) (f g : Fn M) (i : N M) := dot m (wave k n f i) (wave k n g i)

theorem kernelD (m k n : N M) (v : Inside f) (w : Inside g)
    {i : Γ → N M} (a : Num A i) : ZV A (fun s => kernel m k n f g (i s)) := by
  let b := sampleD m (Num.norm (V.last A))
  exact massD (F:=fun s r => wave k n f (i s) r * wave k n g (i s) r) m
    ((waveD k n (FnV.fixed v) a.up b).mul (waveD k n (FnV.fixed w) a.up b))

theorem kernel0 (m k n : N M) (v : Inside f) (w : Inside g) :
    kernel m k n f g 0 = volume m := by
  simp only [kernel,dot,wave0 k n v,wave0 k n w,massC]
  grind

theorem wave_idle (k n i : N M) (v : Inside f) (r : Real M) :
    wave k n f i (toggleBit i r) = wave k n f i r := by
  apply wave_flat k n v i
  intro j l
  rw [toggled,ite_eq_right (ne_of_lt l)]

theorem wave_pair (n : N M) (v : Inside f) (w : Inside g) (a : f i ≤ k) (b : g i ≤ k)
    (r : Real M) :
    wave k n f (S i) r * wave k n g (S i) r +
    wave k n f (S i) (toggleBit i r) * wave k n g (S i) (toggleBit i r) =
      chord k n (f i) (g i) * (wave k n f i r * wave k n g i r) := by
  rw [waveS v a,waveS w b,waveS v a,waveS w b,wave_idle k n i v,wave_idle k n i w,toggled]
  rcases bit_cases r i with p|p <;>
    simp [p,bx,IU823FO.bool,nz,Ne.symm nz,chord] <;> grind

theorem kernelS (n : N M) (v : Inside f) (w : Inside g) (a : f i ≤ k) (b : g i ≤ k)
    (l : i < m) :
    2 * kernel m k n f g (S i) = chord k n (f i) (g i) * kernel m k n f g i := by
  let P := fun r => wave k n f (S i) r * wave k n g (S i) r
  have p : ZR P := (waveR k n _ v).mul (waveR k n _ w)
  have y : Flat m P := by
    intro r s z
    have u : Agree r s (S i) := fun j h => z _ (tll h (Sle.mpr l))
    unfold P
    rw [wave_flat k n v _ _ _ u,wave_flat k n w _ _ _ u]
  have t : ZR (fun r => P (toggleBit i r)) := fun _ _ _ r => p (toggleD (Num.const _) r)
  have x := massEq m (wave_pair n v w a b)
  rw [massAdd m p t,massMul _ ((waveR _ _ _ v).mul (waveR _ _ _ w)),
    massPerm (T:=toggleBit i) (fun _ _ _ r => toggleD (Num.const i) r)
      (toggle_inv _) (toggle_flat _) p y] at x
  change 2 * mass m P = _
  unfold kernel dot
  grind

end Switch
end IU222FO.Decode
