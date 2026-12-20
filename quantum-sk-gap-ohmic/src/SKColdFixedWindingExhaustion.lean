module
public import SKColdPhysicalSummableCover
public import SKColdPhysicalRenewalTightness
public import SKColdBoundedMeshLimit
public import SKColdFreeMeshPhysicalLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold
open Winding Current

/-- Literal finite free intervals from the lattice cover, whose
    distance window and retarded cutoff both exhaust at each mesh. -/
def fixedWindingLineCut (g : Grid) (r : ℕ→ℕ) (hr : ∀ m,0<r m)
    (Γ : ℝ) (K : ℝ→ℝ) (z : ℕ→ℤ) (m n : ℕ) : ℝ≥0∞ :=
  letI : NeZero (r m) := ⟨(hr m).ne'⟩
  physicalLineCut (r:=r m) Γ (g.step m) K n (z m)

def fixedWindingLine (g : Grid) (r : ℕ→ℕ) (hr : ∀ m,0<r m)
    (Γ : ℝ) (K : ℝ→ℝ) (z : ℕ→ℤ) (m : ℕ) : ℝ≥0∞ :=
  ⨆ n : ℕ,fixedWindingLineCut g r hr Γ K z m n

/-- The original continuum line candidate is the free-window
    covariance exhaustion, not a wired or biased specification. -/
def freeWindowSup (μ : Measure PathP) (K : ℝ→ℝ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ T : ℕ,ENNReal.ofReal
    (freeResponse μ T K (fun y=>signP y 0*signP y t))

/-- At one fixed winding, the literal exterior-current error in
    ordinary time units. The second tail is recentered at the mark. -/
def windingExteriorError (g : Grid) (Γ : ℝ) (K : ℝ→ℝ)
    (z : ℕ→ℤ) (T m : ℕ) : ℝ≥0∞ :=
  let h := g.step m
  mass (physicalBath K h) *
    (tail h T (physicalRenewal Γ K h) +
     tail h ((T:ℝ)-|h*(z m:ℝ)|) (physicalRenewal Γ K h))

theorem fixedWindingExteriorError_small (g : Grid) {Γ : ℝ} (hΓ : 0<Γ)
    {K : ℝ→ℝ} (hI : Integrable K) (he : Function.Even K)
    (hn : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ)
    {z : ℕ→ℤ} {t : ℝ} (hz : Tendsto (fun m=>g.step m*(z m:ℝ)) atTop (𝓝 t))
    {ε : ℝ≥0∞} (hε : 0<ε) :
    ∃ T : ℕ, ∀ᶠ m in atTop,windingExteriorError g Γ K z T m≤ε := by
  obtain ⟨h₀,h₀p,hR⟩ := physicalRenewal_uniform_tight hΓ hI he hn hm hs
  let B : ℝ≥0∞ := ENNReal.ofReal ((∫ t,K t)+K 0)
  let C : ℝ≥0∞ := 2*(B+1)
  have hBf : B≠∞ := ENNReal.ofReal_ne_top
  have hCp : 0<C := ENNReal.mul_pos (by norm_num)
    (zero_lt_one.trans_le (le_add_of_nonneg_left zero_le)).ne'
  have hCf : C≠∞ := ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hBf,by norm_num⟩)
  let δ := ε/C
  have hδ : 0<δ := ENNReal.div_pos_iff.mpr ⟨hε.ne',hCf⟩
  have hδC : δ*C=ε := ENNReal.div_mul_cancel hCp.ne' hCf
  obtain ⟨R,hRp,hT⟩ := hR δ hδ
  obtain ⟨T,hTbig⟩ := exists_nat_gt (R+(|t|+1))
  have hAbs : Continuous (fun x : ℝ=>|x|) := by fun_prop
  have hzb : ∀ᶠ m in atTop, |g.step m*(z m:ℝ)| < |t| + 1 :=
    ((hAbs.continuousAt.tendsto).comp hz).eventually (gt_mem_nhds (by linarith))
  refine ⟨T,?_⟩
  filter_upwards [g.fine.eventually (gt_mem_nhds h₀p),
    g.fine.eventually (gt_mem_nhds zero_lt_one),hzb] with m h₁ h₂ h₃
  let h := g.step m
  have hhp : 0<h := g.pos m
  have hb : mass (physicalBath K h)≤B := by
    apply (physicalBath_mass hhp hI he hn hm).trans
    apply ENNReal.ofReal_le_ofReal
    exact add_le_add le_rfl (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_of_lt h₂) (hn 0))
  have ht := hT h hhp (le_of_lt h₁)
  have r₁ : R≤(T:ℝ) := by linarith [abs_nonneg t]
  have r₂ : R≤(T:ℝ)-|h*(z m:ℝ)| := by
    change |h*(z m:ℝ)| < |t| + 1 at h₃
    linarith
  have hL := (tail_mono_radius r₁ _).trans ht
  have hR' := (tail_mono_radius r₂ _).trans ht
  change mass (physicalBath K h)*
    (tail h T (physicalRenewal Γ K h)+tail h ((T:ℝ)-|h*(z m:ℝ)|) (physicalRenewal Γ K h))≤ε
  calc
    _ ≤ B*(δ+δ) := mul_le_mul' hb (add_le_add hL hR')
    _ = δ*(2*B) := by ring
    _ ≤ δ*C := mul_le_mul' le_rfl (mul_le_mul' le_rfl (le_add_of_nonneg_right zero_le))
    _ = _ := hδC

/-- True fixed-window normalized open-mesh law tends to the continuum
    free Markov window. The cutoff mark is fixed while refining g. -/
theorem fixedWinding_freeMeshPair_limit {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (g : Grid) (T t : ℝ) {K : ℝ→ℝ}
    (hC : Continuous K) (he : Function.Even K) (hn : ∀ s,0≤K s)
    (hm : AntitoneOn K (Ici (0:ℝ))) :
    Tendsto (fun m=>ENNReal.ofReal (freeMeshPair g m T Γ K 0 t)) atTop
      (𝓝 (ENNReal.ofReal (freeResponse μ T K (fun y=>signP y 0*signP y t)))) := by
  have hb (s : ℝ) : |K s|≤K 0 := by
    rw [abs_of_nonneg (hn s)]
    by_cases h : 0≤s
    · exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
    · have hh : 0≤-s := neg_nonneg.mpr (le_of_not_ge h)
      rw [← he s]
      exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hh) hh
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  apply (physical_bounded_box_mesh_limit (μ:=μ) g T 0 t hC (hn 0) hb).congr
  intro m
  exact freeMesh_exact_prior prior g m T K
    (fun a=>spin a (sampleIndex g m 0)*spin a (sampleIndex g m t))

/-- Exhaustion/composition at a fixed winding image. The two explicit
    physical hypotheses are bounded-window crop inclusion and the
    exact two-tail exterior-retarded comparison on the finite graph.
    The limiting law and uniform error removal are consequences, with
    the finite interval exhausted before the nonlocal mesh limit. -/
theorem fixedWinding_to_actual_freeLine {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (hΓ : 0<Γ) (prior : RateP Γ μ) (g : Grid) (r : ℕ→ℕ) (hr : ∀ m,0<r m)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hn : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ)
    {z : ℕ→ℤ} {t : ℝ} (hz : Tendsto (fun m=>g.step m*(z m:ℝ)) atTop (𝓝 t))
    (crop : ∀ T : ℕ, ∀ᶠ m in atTop, ∃ n,
      ENNReal.ofReal (freeMeshPair g m T Γ K 0 t) ≤ fixedWindingLineCut g r hr Γ K z m n)
    (exterior : ∀ T : ℕ, ∀ᶠ m in atTop, ∀ n,
      fixedWindingLineCut g r hr Γ K z m n ≤
        ENNReal.ofReal (freeMeshPair g m T Γ K 0 t)+windingExteriorError g Γ K z T m) :
    Tendsto (fixedWindingLine g r hr Γ K z) atTop (𝓝 (freeWindowSup μ K t)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨T,hT⟩ := lt_iSup_iff.mp hl
    have hL := (fixedWinding_freeMeshPair_limit prior g T t hC he hn hm).eventually (lt_mem_nhds hT)
    filter_upwards [hL,crop T] with m hm' hcp
    obtain ⟨n,h⟩ := hcp
    exact hm'.trans_le (h.trans (le_iSup (fixedWindingLineCut g r hr Γ K z m) n))
  · intro u hu
    obtain ⟨a,ha,hau⟩ := exists_between hu
    obtain ⟨b,hb,hba⟩ := exists_between ha
    let ε := a-b
    have hε : 0<ε := tsub_pos_of_lt hba
    obtain ⟨T,hT⟩ := fixedWindingExteriorError_small g hΓ hI he hn hm hs hz hε
    have hB : ENNReal.ofReal
        (freeResponse μ T K (fun y=>signP y 0*signP y t))<b :=
      (le_iSup (fun T : ℕ=>ENNReal.ofReal
        (freeResponse μ T K (fun y=>signP y 0*signP y t))) T).trans_lt hb
    have hL := (fixedWinding_freeMeshPair_limit prior g T t hC he hn hm).eventually (gt_mem_nhds hB)
    filter_upwards [hT,hL,exterior T] with m hεm hb' cmp
    apply lt_of_le_of_lt _ hau
    apply iSup_le
    intro n
    calc
      _ ≤ _ := cmp n
      _ ≤ b+ε := add_le_add hb'.le hεm
      _ = a := add_tsub_cancel_of_le hba.le

end SKCold
end

#print axioms SKCold.fixedWindingExteriorError_small
#print axioms SKCold.fixedWinding_freeMeshPair_limit
#print axioms SKCold.fixedWinding_to_actual_freeLine
