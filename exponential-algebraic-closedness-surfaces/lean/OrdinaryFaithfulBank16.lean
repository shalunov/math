module
public import OrdinaryTrueLocus16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {p n d:ℕ}{W:Set (Point (n+1))}{L:Layout W d}{C:Catalogue L}{S:Set (Vec p)}{π:Vec p→L[ℂ]Vec 3}
   {U:Ultrafilter ℕ}{A:Rows 2 (n+1)}{R:Branch p (n+1)}{B:TraceBank S π}
def GramBank.Faithful (G:GramBank U C A R B):Prop:=G.μ≪Measure.sum G.ν
theorem faithful_gramBank (pr:ClosedPrime S)(up:¬AtLeast S id 4)(cone:∀a:ℂ,a≠0→∀x∈S,a • x∈S)
    (C:Catalogue L)(A:Rows 2 (n+1))(R:Branch p (n+1))(B:TraceBank S π)(U:Ultrafilter ℕ)(late:(U:Filter ℕ)≤atTop):
    ∃G:GramBank U C A R B,G.Faithful ∧ ∀s,Measurable (G.D s):=by
  choose ν reg fin tests scale using fun s=>actual_row_log pr up cone C A R B (obsRow s) U late
  letI (s:Obs p):IsFiniteMeasureOnCompacts (ν s):=fin s
  obtain ⟨μ,finite,ac,back⟩:=exists_isFiniteMeasure_absolutelyContinuous (Measure.sum ν)
  letI:IsFiniteMeasure μ:=finite
  have ab(s):ν s≪μ:=(Measure.absolutelyContinuous_sum_right (μs:=ν) s Measure.AbsolutelyContinuous.rfl).trans ac
  let D:=fun s x=>((ν s).rnDeriv μ x).toReal
  have dl s:LocallyIntegrable (D s) μ:=locallyIntegrable_iff.mpr fun K kc=>Measure.integrableOn_toReal_rnDeriv (μ:=ν s) (ν:=μ) kc.measure_lt_top.ne
  refine ⟨⟨ν,reg,fin,μ,finite,D,fun _ _=>ENNReal.toReal_nonneg,dl,fun s f=>integral_toReal_rnDeriv_mul (ab s),?_,fun s f fc fk=>(tests s f fc fk).1,fun s f fc fk=>(tests s f fc fk).2,scale⟩,back,fun s=>(Measure.measurable_rnDeriv _ _).ennreal_toReal⟩
  intro s f;simpa only [Complex.real_smul] using integral_rnDeriv_smul (f:=f) (ab s)
theorem GramBank.faithful_locus (G:GramBank U C A R B)(faith:G.Faithful)(late:(U:Filter ℕ)≤atTop)(sc:IsClosed S)
    {j:Branch d (n+1)}(jf:j∈L.jets)(jp:j.range=(realRows A).ker):
    ∀ᵐx ∂G.μ,x∈C.traceLocus S R:=by
  let Z:=C.traceLocus S R
  have zc:IsClosed Z:=sc.inter ((isClosed_iUnion_of_finite (fun i:Occupied C.occ=>(C.bank i).closed)).preimage (continuous_pi (fun k=>Complex.continuous_re.comp ((continuous_apply k).comp (phase R).continuous))))
  have null(s):G.ν s Zᶜ=0:=by
    have supp:(G.ν s).support∈ae (G.ν s):=Measure.support_mem_ae
    exact mem_of_superset supp (C.true_support G late s sc jf jp)
  apply ae_iff.mpr;apply faith
  change (Measure.sum G.ν) Zᶜ=0;rw [Measure.sum_apply _ zc.measurableSet.compl];simp [null]
end EAC.ResultI.StrictCone.Newton16
end
