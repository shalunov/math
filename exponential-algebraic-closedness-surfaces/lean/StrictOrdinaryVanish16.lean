module
public import StrictUndisplacedMass16
public import StrictDeficientContact16
public import WeightedGraphMeasure15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal Function
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Toric16.General16 Ordinary16 Weighted15
variable {e n d:ℕ}{X:Set (Vec n)}{W:Set (Point n)}{L:Layout W d}
def nearCell (K:Set (Vec n))(S:Set (WeightCone n))(ε:ℝ):Set (Vec n):=
  K∩ realVector ⁻¹' thickening ε S
def jacMeasure {π:Vec n→Vec 2}(B:TraceBank X π)(A:Rows 2 n):Measure (Vec n):=
  B.graphMeasure (fun χ z=>detDensity (addMap A ∘ χ) z^2)

theorem Catalogue.undisplaced_small (C:Catalogue L)(M:Model W e)(ih:Fin d)(i:Occupied C.occ)
    (hx:ClosedPrime X)(dim:¬AtLeast X id 3)(conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X)(no:¬OrdinarySheet W X)
    (A:Rows 2 n)(hi:Indep A)(plane:i.val.2.val.range=(realRows A).ker)
    (K:Set (Vec n))(kc:IsCompact K)(kx:K⊆X){π:Vec n→Vec 2}(B:TraceBank X π):
    ∀δ:ℝ,0<δ→∀ᶠε:ℝ in 𝓝[>] 0,jacMeasure B A (nearCell K (C.bank i).carrier ε) ≤ ENNReal.ofReal (δ*ε^2):=by
  intro δ dp
  let S:=(C.bank i).carrier
  have rm:Continuous (realVector (n:=n)):=continuous_pi (fun j=>Complex.continuous_re.comp (continuous_apply j))
  have mz (ε:ℝ):MeasurableSet (nearCell K S ε):=kc.isClosed.measurableSet.inter ((isOpen_thickening.measurableSet).preimage rm.measurable)
  by_cases dom:Dominant X (addMap A)
  · have sc:IsClosed S:=(C.bank i).closed
    have sk:S⊆(realRows A).ker:=fun z hz=>by change z∈(C.bank i).carrier at hz;rw [C.bank_carrier] at hz;obtain ⟨v,hv,rfl⟩:=hz;rw [←plane];exact LinearMap.mem_range_self _ v
    have null:=C.cell_null_contact M ih i hx dim conic no A hi plane dom
    filter_upwards [vanishing_strip hx dim A S sc sk null K kc kx δ dp] with ε bound
    let Z:=nearCell K S ε
    change B.graphMeasure _ Z≤_
    rw [B.graphMeasure_apply _ _ (mz _)]
    obtain ⟨sm,inj,_,dis⟩:=B.graphs
    exact bound (fun j:B.Index=>B.Ω j.1) (B.piece Z) (fun j=>B.g j.1 j.2)
      (fun j=>B.opn _) (B.piece_meas (mz _)) (fun j=>(inter_subset_left.trans (B.sub j.1))) sm
      (fun i=>(inj i).mono inter_subset_left) (fun j v h=>h.2.1) (by intro a a' dif;exact (dis dif).mono (image_mono inter_subset_left) (image_mono inter_subset_left))
      (fun i v h=>(mem_thickening_iff.mp h.2.2))
  apply Eventually.of_forall;intro ε
  change B.graphMeasure _ _≤_;rw [B.graphMeasure_apply _ _ (mz _)]
  have zero(j:B.Index)(v)(hv:v∈B.piece (nearCell K S ε) j):detDensity (addMap A ∘ B.g j.1 j.2) v=0:=by
    have ho:=B.sub j.1 hv.1
    apply deficient_det_zero ((B.charts _ _ ho).1 _) _ dom
    filter_upwards [(B.opn j.1).mem_nhds ho] with t ok
    have inX:B.g j.1 j.2 t∈X∩π ⁻¹' {t}:=(B.charts j.1 t ok).2.2.symm ▸ mem_range_self j.2
    exact inX.1
  have iz (j:B.Index):(∫⁻v in B.piece (nearCell K S ε) j,detDensity (addMap A ∘ B.g j.1 j.2) v^2)=0:=by
    calc _=∫⁻_ in B.piece (nearCell K S ε) j,(0:ℝ≥0∞):=setLIntegral_congr_fun (B.piece_meas (mz _) j) (fun t ht=>by rw [zero j _ ht];simp)
         _=0:=lintegral_zero
  simp only [iz,tsum_zero,zero_le]

theorem Catalogue.undisplaced_vanish (C:Catalogue L)(M:Model W e)(ih:Fin d)(i:Occupied C.occ)
    (hx:ClosedPrime X)(dim:¬AtLeast X id 3)(conic:∀x∈X,∀c:ℂ,c≠0→c • x∈X)(no:¬OrdinarySheet W X)
    (A:Rows 2 n)(hi:Indep A)(plane:i.val.2.val.range=(realRows A).ker)
    (K:Set (Vec n))(kc:IsCompact K)(kx:K⊆X){π:Vec n→Vec 2}(B:TraceBank X π):
    Tendsto (fun ε:ℝ=>ENNReal.ofReal (ε^2)⁻¹ *jacMeasure B A (nearCell K (C.bank i).carrier ε)) (𝓝[>] 0) (𝓝 0):=by
  apply ENNReal.tendsto_nhds_zero.mpr;intro a ap
  obtain ⟨δ,_,st,ea⟩:=ENNReal.lt_iff_exists_real_btwn.mp ap
  filter_upwards [C.undisplaced_small M ih i hx dim conic no A hi plane K kc kx B δ (ENNReal.ofReal_pos.mp st),self_mem_nhdsWithin] with ε mass (ep:0<ε)
  calc ENNReal.ofReal (ε^2)⁻¹ * _ ≤ ENNReal.ofReal (ε^2)⁻¹ * ENNReal.ofReal (δ*ε^2):=mul_le_mul_right mass _
       _ = ENNReal.ofReal δ:=by rw [←ENNReal.ofReal_mul (by positivity)];congr 1;field_simp
       _ ≤ a:=ea.le
end EAC.ResultI.StrictCone.Newton16
end
