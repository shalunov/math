module
public import StrictContactChangeBasis16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Toric16.General16 Ordinary16 Weighted15
variable {n:ℕ} {X:Set (Vec n)} {π:Vec n→Vec 2}

theorem cut_graph_mass (B:TraceBank X π)(L:(Vec 2→Vec n)→Vec 2→ℝ≥0∞)
    (K Z:Set (Vec n))(kM:MeasurableSet K)(zM:MeasurableSet Z)(sub:Z⊆K)
    (w:Vec n→ℝ≥0∞)(b:ℝ≥0∞)(fin:b≠⊤)(bound:∀x∈K,w x≤b)(zero:∀x∈K,x∉Z→w x=0):
    B.graphMeasure (fun χ t=>w (χ t)*L χ t) K ≤ b*B.graphMeasure L Z:=by
  rw [B.graphMeasure_apply _ _ kM,B.graphMeasure_apply _ _ zM,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum; intro i
  let g:=B.g i.1 i.2
  have sm:B.piece Z i⊆B.piece K i:=fun _ h=>⟨h.1,sub h.2⟩
  calc _ ≤ ∫⁻u in B.piece K i,(B.piece Z i).indicator (fun y=>b*L g y) u:=by
             apply setLIntegral_mono' (B.piece_meas kM i)
             intro u hu; by_cases hz:u∈B.piece Z i
             · rw [indicator_of_mem hz];exact mul_le_mul_left (bound _ hu.2) _
             · rw [indicator_of_notMem hz,zero _ hu.2 (fun h=>hz ⟨hu.1,h⟩),zero_mul]
       _ = _:=by rw [lintegral_indicator (B.piece_meas zM i),Measure.restrict_restrict (B.piece_meas zM i),inter_eq_left.mpr sm,lintegral_const_mul' _ _ fin]

variable {e d:ℕ}{W:Set (Point n)}{L:Layout W d}
theorem Catalogue.undisplaced_mollifier (C:Catalogue L)(M:Model W e)(ih:Fin d)(i:Occupied C.occ)
    (hx:ClosedPrime X)(dim:¬AtLeast X id 3)(conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X)(no:¬OrdinarySheet W X)
    (A:Rows 2 n)(hi:Indep A)(plane:i.val.2.val.range=(realRows A).ker)
    (K:Set (Vec n))(kc:IsCompact K)(kx:K⊆X)(B:TraceBank X π)(T:Vec 2→L[ℂ]Vec 2)
    (c r:ℝ)(cn:0≤c)(rp:0<r)(w:ℝ→Vec n→ℝ≥0∞)
    (bound:∀ᶠε:ℝ in 𝓝[>]0,∀x∈K,w ε x≤ENNReal.ofReal (c/ε^2))
    (supp:∀ᶠε:ℝ in 𝓝[>]0,∀x∈K,realVector x∉thickening (r*ε) (C.bank i).carrier→w ε x=0):
    Tendsto (fun ε=>B.graphMeasure (fun χ t=>w ε (χ t)*detDensity (T∘addMap A∘χ) t^2) K) (𝓝[>]0) (𝓝 0):=by
  have rt:Tendsto (fun ε:ℝ=>r*ε) (𝓝[>]0) (𝓝[>]0):=by
    apply tendsto_nhdsWithin_iff.mpr;constructor
    · simpa using (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) : Tendsto (fun ε:ℝ=>r*ε) (𝓝[>]0) (𝓝 (r*0)))
    · filter_upwards [self_mem_nhdsWithin] with ε (ep:0<ε) using mul_pos rp ep
  let μ:=jacMeasure B A
  let S:=(C.bank i).carrier
  have bv:=C.undisplaced_vanish M ih i hx dim conic no A hi plane K kc kx B
  have lim:Tendsto (fun ε:ℝ=>ENNReal.ofReal (c*r^2*‖T.det‖^2) * (ENNReal.ofReal ((r*ε)^2)⁻¹ * μ (nearCell K S (r*ε)))) (𝓝[>]0) (𝓝 0):=by
    simpa only [mul_zero,Function.comp_apply,μ,S] using ENNReal.Tendsto.const_mul (bv.comp rt) (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (Eventually.of_forall (fun _=>by positivity))
  filter_upwards [bound,supp,self_mem_nhdsWithin] with ε bd hs (ep:0<ε)
  let Z:=nearCell K S (r*ε)
  have rm:Continuous (realVector (n:=n)):=continuous_pi (fun j=>Complex.continuous_re.comp (continuous_apply j))
  have mz:MeasurableSet Z:=kc.isClosed.measurableSet.inter (isOpen_thickening.measurableSet.preimage rm.measurable)
  calc _ ≤ ENNReal.ofReal (c/ε^2)*B.graphMeasure _ Z:=cut_graph_mass B _ K Z kc.isClosed.measurableSet mz inter_subset_left (w ε) _ ENNReal.ofReal_ne_top bd (fun x hx nz=>hs x hx (fun z=>nz ⟨hx,z⟩))
       _ = _:=by
         rw [bank_changed_frame B T Z mz,←mul_assoc,←mul_assoc]
         congr 1
         rw [←ENNReal.ofReal_pow (norm_nonneg _),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
         congr 1;field_simp
end EAC.ResultI.StrictCone.Newton16
end
