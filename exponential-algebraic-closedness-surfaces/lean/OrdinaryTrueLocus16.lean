module
public import OrdinarySharedSupport16
public import OrdinaryWallLimit16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory CompactlySupportedContinuousMap
open scoped Classical ENNReal CompactlySupported
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {p n d:ℕ}{W:Set (Point (n+1))}{L:Layout W d}{C:Catalogue L}{S:Set (Vec p)}{π:Vec p→L[ℂ]Vec 3}
   {U:Ultrafilter ℕ}{A:Rows 2 (n+1)}{R:Branch p (n+1)}{B:TraceBank S π}
def Catalogue.traceLocus {N:ℕ}{V:Set (Point N)}{J:Layout V d}(C:Catalogue J)(S:Set (Vec p))(R:Branch p N):Set (Vec p):=
  S∩(fun x=>realVector (phase R x)) ⁻¹' ⋃i:Occupied C.occ,(C.bank i).carrier
theorem Catalogue.true_support (C:Catalogue L)(G:GramBank U C A R B)(late:(U:Filter ℕ)≤atTop)(s:Obs p)(sc:IsClosed S)
    {j:Branch d (n+1)}(jf:j∈L.jets)(jp:j.range=(realRows A).ker):
    (G.ν s).support⊆C.traceLocus S R:=by
  let F:=fun x:Vec p=>realVector (phase R x)
  have fc:Continuous F:=continuous_pi (fun k=>Complex.continuous_re.comp ((continuous_apply k).comp (phase R).continuous))
  have zc:IsClosed (C.traceLocus S R):=sc.inter ((isClosed_iUnion_of_finite (fun (i:Occupied C.occ)=>(C.bank i).closed)).preimage fc)
  apply G.support_of_eventual late s _ zc
  intro K kc sep
  have pts(i:Occupied C.occ):Disjoint (F '' (K∩S)) (C.bank i).carrier:=by
    apply Set.disjoint_left.mpr;rintro _ ⟨x,hx,rfl⟩ inc
    exact sep hx.1 ⟨hx.2,mem_iUnion.mpr ⟨i,inc⟩⟩
  have one (i:Occupied C.occ):∀ᶠε:ℝ in 𝓝[>]0,B.graphMeasure (C.cylinderDensity i (commonQ C A i) (phase R) (cellFrame A C R (obsRow s) i) ε) K=0:=by
    obtain ⟨δ,dp,dis⟩:=(pts i).exists_thickenings ((kc.inter_right sc).image fc) (C.bank i).closed
    obtain ⟨r,rp,zero⟩:=C.common_support A jf jp i
    have little:Tendsto (fun ε:ℝ=>r*ε) (𝓝[>]0) (𝓝 0):=by simpa using (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id):Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 (r*0)))
    filter_upwards [little.eventually_lt_const dp,self_mem_nhdsWithin] with ε small (ep:0<ε)
    rw [B.graphMeasure_apply _ K kc.measurableSet];apply ENNReal.tsum_eq_zero.mpr;intro a
    apply lintegral_eq_zero_of_ae_eq_zero
    apply (ae_restrict_iff' (B.piece_meas kc.measurableSet a)).mpr (ae_of_all _ ?_)
    intro u hu
    have inc:B.g a.1 a.2 u∈K∩S:=⟨hu.2,B.graphs.2.2.1 a hu.1⟩
    have miss:F (B.g a.1 a.2 u)∉thickening (r*ε) (C.bank i).carrier:=fun bad=>Set.disjoint_left.mp dis (self_subset_thickening dp _ ⟨_,inc,rfl⟩) (thickening_mono small.le _ bad)
    have zz:=zero ε ep _ miss
    change ENNReal.ofReal (C.coefficient i _ ε (F (B.g a.1 a.2 u)))*_=0
    rw [show C.coefficient i (commonQ C A i) ε (F (B.g a.1 a.2 u))=0 from zz];simp
  have all:=Filter.eventually_all.mpr one
  filter_upwards [all] with ε cut;unfold measureRow Catalogue.component;rw [Measure.finsetSum_apply];simp [cut]
end EAC.ResultI.StrictCone.Newton16
end
