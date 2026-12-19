module
public import Peak
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {n : ℕ}

def embed (B : ℂ) (p : Point n) : Option (Coord n) → ℂ
  | none => B
  | some i => coords p i

theorem embed_energy (B : ℂ) (p : Point n) :
    energy (embed B p) = ‖B‖^2 + energy (coords p) := by
  unfold energy
  rw [Fintype.sum_option]
  rfl

theorem coord_deriv {γ : ℂ → Point n} {v : Point n} {z : ℂ}
    (h : HasDerivAt γ v z) (j : Coord n) :
    HasDerivAt (fun t => coords (γ t) j) (coords v j) z := by
  cases j with
  | inl i => exact (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ => ℂ) i _).comp_hasDerivAt z ((hasFDerivAt_fst (𝕜 := ℂ) (p := γ z)).comp_hasDerivAt z h)
  | inr i => exact (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ => ℂ) i _).comp_hasDerivAt z ((hasFDerivAt_snd (𝕜 := ℂ) (p := γ z)).comp_hasDerivAt z h)

theorem embed_disc (B : ℂ) {γ : ℂ → Point n} (h : Disc γ) {w : ℂ → ℂ}
    (hw : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ w z) :
    ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ (fun z => w z • embed B (γ z)) z := by
  filter_upwards [h,hw] with z hz hw'
  apply hw'.smul
  apply differentiableAt_pi.mpr
  rintro (_|i)
  · exact differentiableAt_const _
  · exact (coord_deriv hz.hasDerivAt i).differentiableAt

theorem embed_rigid {B : ℂ} (hb : B ≠ 0) {γ : ℂ → Point n} {v : Point n}
    (h : HasDerivAt γ v 0) {w : ℂ → ℂ} (hw : DifferentiableAt ℂ w 0)
    (hn : w 0 ≠ 0) {a : ℂ} (he : HasDerivAt (fun z => w z • embed B (γ z))
      (a • (w 0 • embed B (γ 0))) 0) : v = 0 := by
  have hcoord (i : Option (Coord n)) :
      HasDerivAt (fun z => w z * embed B (γ z) i)
        (a * (w 0 * embed B (γ 0) i)) 0 :=
    (hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ => ℂ) i _).comp_hasDerivAt _ he
  have h₀ : deriv w 0 = a * w 0 := by
    apply mul_right_cancel₀ hb
    rw [mul_assoc a]
    exact (hw.hasDerivAt.mul_const B).unique (hcoord none)
  have hz (i : Coord n) : coords v i = 0 := by
    have h' := (hw.hasDerivAt.mul (coord_deriv h i)).unique (hcoord (some i))
    change deriv w 0 * coords (γ 0) i + w 0 * coords v i = a * (w 0 * coords (γ 0) i) at h'
    rw [h₀,mul_assoc,add_eq_left] at h'
    exact (mul_eq_zero.mp h').resolve_left hn
  exact Prod.ext (funext fun i => hz (.inl i)) (funext fun i => hz (.inr i))

theorem no_peak {B : ℂ} (hb : B ≠ 0) {V : Set (Point n)} {p : Point n} (hp : RegularAt V p)
    {D : Point n → Vec n} (hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ D q) (hn : D p ≠ 0)
    {w : Point n → ℂ} (hw : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ w q) (hw0 : w p ≠ 0)
    {C : ℝ} (he : ‖w p‖^2 * energy (embed B p) = C * energy (D p))
    (h : ∀ᶠ q in 𝓝[V] p, ‖w q‖^2 * energy (embed B q) ≤ C * energy (D q)) :
    False := by
  obtain ⟨γ,v,a,h0,hγ,hV,hv,hv',ha⟩ := radial_disc hp hd.self_of_nhds hn
  have ht : Tendsto γ (𝓝 0) (𝓝 p) := by rw [← h0]; exact hv.continuousAt
  have hD : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ (D ∘ γ) z :=
    (hγ.and (ht.eventually hd)).mono fun z hz => hz.2.comp z hz.1
  have hW : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ (w ∘ γ) z :=
    (hγ.and (ht.eventually hw)).mono fun z hz => hz.2.comp z hz.1
  apply hv'
  apply embed_rigid hb hv hW.self_of_nhds (by rw [Function.comp_apply,h0]; exact hw0) (a := a)
  apply projective_peak (C := C) hD (embed_disc B hγ hW)
  · rw [Function.comp_apply,h0]; exact ha
  · rwa [energy_smul,Function.comp_apply,Function.comp_apply,h0]
  · filter_upwards [(tendsto_nhdsWithin_iff.mpr ⟨ht,hV⟩).eventually h] with z hz
    rw [energy_smul]
    exact hz
end EAC.ResultI
end
