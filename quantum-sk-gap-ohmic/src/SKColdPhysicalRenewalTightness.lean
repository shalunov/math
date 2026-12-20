module
public import SKColdPhysicalMeshTightness
public import SKColdWindingRenewalTail

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal Classical
namespace SKCold.Winding

/-- R102's actual ordinary-time mesh renewal has a tight mass uniformly over
sufficiently fine h. The h factor is included in F and K, and no uniform
summability assumption is imposed on the result. -/
theorem physicalRenewal_uniform_tight {Γ : ℝ} (hΓ : 0<Γ) {K : ℝ → ℝ}
    (hI : Integrable K) (he : Function.Even K) (hn : ∀ t,0≤K t)
    (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ) :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ ε : ℝ≥0∞, 0<ε →
      ∃ R : ℝ, 0≤R ∧ ∀ h : ℝ, 0<h → h≤h₀ →
        tail h R (physicalRenewal Γ K h) ≤ ε := by
  obtain ⟨h₀,h₀p,h₀1,A,ρ,ha,hρ,hM⟩ := physical_strict_mesh_margin hΓ hI he hn hm hs
  let B : ℝ≥0∞ := ENNReal.ofReal ((∫ x,K x)+K 0)
  have hb : B≠∞ := ENNReal.ofReal_ne_top
  have hB (h : ℝ) (hh : 0<h) (hh0 : h≤h₀) : mass (physicalBath K h)≤B :=
    (physicalBath_mass hh hI he hn hm).trans (ENNReal.ofReal_le_ofReal
      (add_le_add le_rfl (by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hh0.trans h₀1) (hn 0))))
  refine ⟨h₀,h₀p,?_⟩
  intro ε hε
  let E := ε/2
  have hEp : 0<E := ENNReal.div_pos_iff.mpr ⟨hε.ne',by norm_num⟩
  have hρd : (1-ρ : ℝ≥0∞)⁻¹≠∞ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ).ne'
  have ht : Tendsto (fun j : ℕ => A*ρ^j*(1-ρ)⁻¹) atTop (𝓝 0) := by
    have hq : Tendsto (fun j : ℕ => A*ρ^j) atTop (𝓝 (A*0)) :=
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ) (Or.inr ha)
    simpa only [mul_zero,zero_mul] using
      ENNReal.Tendsto.mul_const (b := (1-ρ)⁻¹) hq (Or.inr hρd)
  have hEv : ∀ᶠ j : ℕ in atTop, A*ρ^j*(1-ρ)⁻¹<E := ht (gt_mem_nhds hEp)
  obtain ⟨j,hj⟩ := hEv.exists
  let Q : ℝ≥0∞ := 1+(j:ℝ≥0∞)*(1+(j:ℝ≥0∞)*(A*(A+B)))
  have hQ0 : Q≠0 := by
    dsimp [Q]
    exact ne_of_gt (zero_lt_one.trans_le (le_add_of_nonneg_right zero_le))
  have hQf : Q≠∞ := by
    dsimp [Q]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top j)
        (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top j)
            (ENNReal.mul_ne_top ha (ENNReal.add_ne_top.mpr ⟨ha,hb⟩))⟩)⟩
  let δ := E/Q
  have hδ : 0<δ := ENNReal.div_pos_iff.mpr ⟨hEp.ne',hQf⟩
  have hδQ : δ*Q=E := ENNReal.div_mul_cancel hQ0 hQf
  obtain ⟨S,hS,hT⟩ := physical_input_uniform_tail hΓ hI he hn hm hδ
  refine ⟨((j:ℝ)+1)*(S+S),by positivity,?_⟩
  intro h hh hh0
  let F := physicalFree Γ h
  let Kₕ := physicalBath K h
  let P := latticeConv Kₕ F
  obtain ⟨hf,hp⟩ := hM h hh hh0
  obtain ⟨hF,hK⟩ := hT h hh (hh0.trans h₀1)
  have hFa : tail h (S+S) F≤δ := (tail_mono_radius (by linarith : S≤S+S) _).trans hF
  have hPa : tail h (S+S) P≤δ*(A+B) := by
    calc
      _ ≤ tail h S Kₕ*mass F +mass Kₕ*tail h S F := tail_latticeConv _ _ _ _ _
      _ ≤ δ*A+B*δ :=
        add_le_add (mul_le_mul' hK hf) (mul_le_mul' (hB h hh hh0) hF)
      _ = _ := by rw [mul_add,mul_comm B δ]
  have hHead : (j:ℝ≥0∞)*(tail h (S+S) F+(j:ℝ≥0∞)*(mass F*tail h (S+S) P)) ≤ E := by
    calc
      _ ≤ (j:ℝ≥0∞)*(δ+(j:ℝ≥0∞)*(A*(δ*(A+B)))) :=
        mul_le_mul' le_rfl (add_le_add hFa (mul_le_mul' le_rfl (mul_le_mul' hf hPa)))
      _ = δ*((j:ℝ≥0∞)*(1+(j:ℝ≥0∞)*(A*(A+B)))) := by ring
      _ ≤ δ*Q := mul_le_mul' le_rfl (le_add_of_nonneg_left zero_le)
      _ = E := hδQ
  have hRest : mass F*ρ^j*(1-ρ)⁻¹≤E :=
    (mul_le_mul' (mul_le_mul' hf le_rfl) le_rfl).trans hj.le
  calc
    _ ≤ _ := renewalTail_bound (by linarith : 0≤S+S) F P j hp hρ.le
    _ ≤ E+E := add_le_add hHead hRest
    _ = ε := by
      rw [←two_mul,mul_comm]
      exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)

end SKCold.Winding
end

#print axioms SKCold.Winding.physicalRenewal_uniform_tight
