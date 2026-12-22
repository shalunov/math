module
public import WeightedTraceBank15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal Function
namespace EAC.ResultI.Weighted15
variable {e n:ℕ} {S:Set (Vec n)} {π:Vec n→Vec e}

theorem TraceBank.trace_lintegral (B:TraceBank S π) (L:(Vec e→Vec n)→Vec e→ℝ≥0∞)
    (loc:∀u f g,f=ᶠ[𝓝 u]g→L f u=L g u)
    (meas:∀i j,AEMeasurable (L (B.g i j)) (volume.restrict (B.part i))):
    (∫⁻u,frameTrace S π L u)=∑'a:B.Index,∫⁻u in B.part a.1,L (B.g a.1 a.2) u:=by
  have sup:(frameTrace S π L).support⊆frameBase S π:=by
    intro u hu;by_contra h
    exact hu (by simp [frameTrace,show ¬Nonempty (FiberFrame S π u) from h])
  rw [←setLIntegral_eq_of_support_subset sup,B.cover,lintegral_iUnion B.measurable B.sep,ENNReal.tsum_sigma']
  apply tsum_congr;intro i
  rw [tsum_fintype,←lintegral_finsetSum' _ (fun j _=>meas i j)]
  apply setLIntegral_congr_fun (B.measurable i);intro u hu
  let F:FiberFrame S π u:=⟨B.J i,B.g i,(B.opn i).eventually_mem (B.sub i hu) |>.mono (fun v hv=>B.charts i _ hv)⟩
  exact frameTrace_eq L loc F

def mask {e n:ℕ} (Z:Set (Vec n)) (L:(Vec e→Vec n)→Vec e→ℝ≥0∞) (g:Vec e→Vec n) (u:Vec e):ℝ≥0∞:=
  if g u∈Z then L g u else 0

def TraceBank.piece (B:TraceBank S π) (Z:Set (Vec n)) (a:B.Index):Set (Vec e):=
  B.part a.1 ∩ (B.g a.1 a.2) ⁻¹' Z

theorem TraceBank.piece_meas (B:TraceBank S π) {Z:Set (Vec n)} (mz:MeasurableSet Z) (a:B.Index):
    MeasurableSet (B.piece Z a):=by
  let i:=a.1
  let g:=B.g a.1 a.2
  have cg:ContinuousOn g (B.part i):= B.graphs.1 a |>.continuousOn |>.mono (B.sub i)
  have mc:Measurable (fun u:↥(B.part i)=>g u):=(continuousOn_iff_continuous_restrict.mp cg).measurable
  have im:B.piece Z a=Subtype.val '' ((fun u:↥(B.part i)=>g u) ⁻¹' Z):=by
    ext x;constructor
    · rintro ⟨hx,hz⟩;exact ⟨⟨x,hx⟩,hz,rfl⟩
    · rintro ⟨y,h,rfl⟩;exact ⟨y.property,h⟩
  rw [im];exact (MeasurableEmbedding.subtype_coe (B.measurable i)).measurableSet_image' (mc mz)

theorem TraceBank.masked_lintegral (B:TraceBank S π) {Z:Set (Vec n)} (mz:MeasurableSet Z)
    (L:(Vec e→Vec n)→Vec e→ℝ≥0∞) (loc:∀u f g,f=ᶠ[𝓝 u]g→L f u=L g u)
    (meas:∀i j,AEMeasurable (L (B.g i j)) (volume.restrict (B.part i))):
    (∫⁻u,frameTrace S π (mask Z L) u)=∑'a:B.Index,∫⁻u in B.piece Z a,L (B.g a.1 a.2) u:=by
  have eq (a:B.Index):Set.EqOn (mask Z L (B.g a.1 a.2)) ((B.piece Z a).indicator (L (B.g a.1 a.2))) (B.part a.1):=by
    intro x hx;by_cases h:B.g a.1 a.2 x∈Z <;>simp [mask,TraceBank.piece,hx,h]
  have ml:∀u f g,f=ᶠ[𝓝 u]g→mask Z L f u=mask Z L g u:=by
    intro u f g h;unfold mask;rw [h.self_of_nhds,loc u f g h]
  rw [B.trace_lintegral (mask Z L) ml (fun i j=>?_)]
  · apply tsum_congr;intro a
    rw [setLIntegral_congr_fun (B.measurable a.1) (eq a),lintegral_indicator (B.piece_meas mz a),Measure.restrict_restrict (B.piece_meas mz a),inter_eq_left.mpr (show B.piece Z a⊆B.part a.1 from inter_subset_left)]
  · exact ((meas i j).indicator (B.piece_meas mz ⟨i,j⟩)).congr ((ae_restrict_iff' (B.measurable i)).mpr (ae_of_all _ fun x hx=>(eq ⟨i,j⟩ hx).symm))
end EAC.ResultI.Weighted15
end
