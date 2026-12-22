module
public import WeightedVagueLimit15
public import WeightedMixedGraphMass15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial Measure
open scoped Classical ENNReal CompactlySupported
namespace EAC.ResultI.Weighted15
variable {e n:ℕ} {S:Set (Vec n)} {π:Vec n→Vec e}

def TraceBank.fullMap (B:TraceBank S π) (a:B.Index):Vec e→Vec n:=(B.part a.1).indicator (B.g a.1 a.2)

theorem TraceBank.fullMap_meas (B:TraceBank S π) (a:B.Index):Measurable (B.fullMap a):=
  ContinuousOn.measurable_piecewise ((B.graphs.1 a).continuousOn.mono (B.sub a.1)) continuousOn_const (B.measurable a.1)

def TraceBank.graphMeasure (B:TraceBank S π) (L:(Vec e→Vec n)→Vec e→ℝ≥0∞):Measure (Vec n):=
  Measure.sum (fun a:B.Index=>((volume.restrict (B.part a.1)).withDensity (L (B.g a.1 a.2))).map (B.fullMap a))

theorem TraceBank.graphMeasure_apply (B:TraceBank S π) (L:(Vec e→Vec n)→Vec e→ℝ≥0∞) (K:Set (Vec n)) (mk:MeasurableSet K):
    B.graphMeasure L K=∑'a:B.Index,∫⁻v in B.piece K a,L (B.g a.1 a.2) v:=by
  rw [TraceBank.graphMeasure,Measure.sum_apply _ mk];apply tsum_congr;intro a
  rw [Measure.map_apply (B.fullMap_meas a) mk,withDensity_apply _ ((B.fullMap_meas a) mk),Measure.restrict_restrict ((B.fullMap_meas a) mk)]
  have eq:(B.fullMap a ⁻¹' K)∩B.part a.1=B.piece K a:=by
    ext x;by_cases h:x∈B.part a.1 <;>simp [TraceBank.fullMap,TraceBank.piece,h]
  rw [eq]

theorem TraceBank.graphMeasure_canonical (B:TraceBank S π) (L:(Vec e→Vec n)→Vec e→ℝ≥0∞)
    (loc:∀u f g,f=ᶠ[𝓝 u]g→L f u=L g u) (meas:∀i j,AEMeasurable (L (B.g i j)) (volume.restrict (B.part i)))
    (K:Set (Vec n)) (mk:MeasurableSet K):B.graphMeasure L K=∫⁻v,frameTrace S π (mask K L) v:=by
  rw [B.graphMeasure_apply L K mk,B.masked_lintegral mk L loc meas]

theorem TraceBank.graphMeasure_supported (B:TraceBank S π) (L:(Vec e→Vec n)→Vec e→ℝ≥0∞) (ms:MeasurableSet S):
    B.graphMeasure L Sᶜ=0:=by
  rw [B.graphMeasure_apply _ _ ms.compl];apply ENNReal.tsum_eq_zero.mpr;intro a
  have eq:B.piece Sᶜ a=∅:=eq_empty_iff_forall_notMem.mpr fun _ h=>h.2 (B.graphs.2.2.1 a h.1)
  simp [eq]

namespace Fan
variable {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- A single regular measure captures all compactly supported tests for an
actual Newton-wall product on an irreducible algebraic surface. Two smoothing
widths may vary independently and boundedly or unboundedly. -/
theorem mixed_vague_cluster {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (π:Vec n→Vec 2) (B:TraceBank S π) (A:I→Vec n→L[ℂ]ℂ) (C:J→Vec n→L[ℂ]ℂ)
    {T:Type*} (U:Ultrafilter T) (a b:T→ℝ) (ap:∀t,0<a t) (bp:∀t,0<b t):
    ∃ν:Measure (Vec n),ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧ ∀f:C_c(Vec n,ℝ),
      Tendsto (fun t=>∫x,f x ∂B.graphMeasure (chartMixed A C (a t) (b t))) U (𝓝 (∫x,f x ∂ν)):=by
  apply vague_ultralimit;intro K kc
  obtain ⟨M,mf,bd⟩:=mixed_mass_finite S pr up A C K kc
  refine ⟨M,mf,fun i=>?_⟩
  rw [B.graphMeasure_apply _ K kc.isClosed.measurableSet]
  exact bd π B (a i) (b i) (ap i) (bp i)
end Fan
end EAC.ResultI.Weighted15
end
