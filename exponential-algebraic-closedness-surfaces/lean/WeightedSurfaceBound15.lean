module
public import WeightedSurfaceTrace15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem surface_absolute_bound {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3) {π:Vec n→Vec 2}
    (bank:TraceBank S π) (f:Vec n→ℂ) (fc:Continuous f) (fh:HasCompactSupport f)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) {ε δ:ℝ} (ep:0<ε) (dp:0<δ):
    ‖(16:ℂ)*leviAction S π emptyRows emptyRows f (wall A ε) (wall B δ)‖ₑ≤
       ∫⁻x,‖f x‖ₑ ∂bank.graphMeasure (chartMixed A B ε δ):=by
  rw [surface_trace S pr up π f fc fh A B ep dp,bank.graphMeasure_lintegral _ (chartMixed_local A B ε δ) (chartMixed_bank_meas bank A B ep dp) _ fc.enorm.measurable]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun u=>?_)
  by_cases h:Nonempty (FiberFrame S π u)
  · simp only [frameTrace,dif_pos h]
    apply (enorm_sum_le ..).trans;apply Finset.sum_le_sum;intro j _
    rw [enorm_mul];apply mul_le_mul_right;rw [←ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (show chartMixed A B ε δ _ u≠⊤ from ENNReal.ofReal_ne_top)]
  · simp [frameTrace,h]

theorem surface_sup_bound {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) (K:Set (Vec n)) (hc:IsCompact K):
    ∃C:ℝ,0≤C ∧ ∀(π:Vec n→Vec 2) (bank:TraceBank S π) (ε δ:ℝ) (_:0<ε) (_:0<δ)
      (f:Vec n→ℂ) (_:Continuous f) (M:ℝ) (_:0≤M) (_:∀x,‖f x‖≤M) (_:∀x∉K,f x=0),
      ‖leviAction S π emptyRows emptyRows f (wall A ε) (wall B δ)‖≤M*C:=by
  obtain ⟨T,fin,bd⟩:=mixed_mass_finite S pr up A B K hc
  refine ⟨T.toReal,ENNReal.toReal_nonneg,?_⟩;intro π bank ε δ ep dp f fc M mn hm off
  let μ:=bank.graphMeasure (chartMixed A B ε δ)
  have kt:μ K≤T:=by rw [show μ K=_ from bank.graphMeasure_apply _ K hc.isClosed.measurableSet];exact bd π bank ε δ ep dp
  have fh:HasCompactSupport f:=HasCompactSupport.of_support_subset_isCompact hc (fun x hx=>by_contra fun out=>hx (off x out))
  have dom (x:Vec n):‖f x‖ₑ≤K.indicator (fun _=>ENNReal.ofReal M) x:=by
    by_cases m:x∈K
    · simpa only [Set.indicator_of_mem m,←ofReal_norm] using ENNReal.ofReal_le_ofReal (hm x)
    · simp [m,off x m]
  have en:‖(16:ℂ)*leviAction S π emptyRows emptyRows f (wall A ε) (wall B δ)‖ₑ≤ENNReal.ofReal M*T:=calc
    _≤∫⁻x,‖f x‖ₑ ∂μ:=surface_absolute_bound pr up bank f fc fh A B ep dp
    _≤∫⁻x,K.indicator (fun _=>ENNReal.ofReal M) x ∂μ:=lintegral_mono dom
    _=ENNReal.ofReal M*μ K:=by rw [lintegral_indicator hc.isClosed.measurableSet,setLIntegral_const]
    _≤_:=mul_le_mul_right kt _
  have real:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) en
  rw [←ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _),norm_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal mn] at real
  norm_num at real; linarith [norm_nonneg (leviAction S π emptyRows emptyRows f (wall A ε) (wall B δ))]
end EAC.ResultI.Weighted15.Fan
end
