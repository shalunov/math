module
public import WeightedPuncturedPhysical16
public import WeightedIntrinsicOrder16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
variable {F G:PhysPlane→ℂ}{p:PhysPlane}
theorem fullMass_off {q:PhysPlane}(ne:F q≠0):fullMass F G q=0:=by
  have no:¬ Nonempty (FullPointNormalization F q):=fun e=>ne e.some.zero
  simp [fullMass,no]
theorem FullPointNormalization.br_ne (A:FullPointNormalization F p)(i:Fin A.atlas.size){t:ℂ}(tn:t≠0):
    A.branch i t≠p:=by
  intro eq
  have same:=(framedHomeo p A.dir A.nonzero).injective (eq.trans (A.br0 i).symm)
  have e:=congrArg Prod.fst same
  change 0+t^(A.atlas.e i)=0+(0:ℂ)^(A.atlas.e i) at e
  exact pow_ne_zero _ tn ((add_left_cancel e).trans (zero_pow (A.atlas.epos i).ne'))
theorem FullPointNormalization.offcenter_order (A:FullPointNormalization F p)(i:Fin A.atlas.size){t:ℂ}
    (m:t∈rootDisc A.atlas.h (A.atlas.e i) \ {0})(intV:(A.atlas.φ i t).2∈ball 0 A.atlas.R)
    (fa:AnalyticAt ℂ F (A.branch i t))(ga:AnalyticAt ℂ G (A.branch i t)):
    fullMass F G (A.branch i t)=(analyticOrderAt (G∘A.branch i) t).toNat:=by
  obtain ⟨τ,rt,ta,_,graph⟩:=A.punctured_chart i m intV
  have ma:=A.analytic_br i t m.1
  have ma':AnalyticAt ℂ (A.branch i) (τ (A.branch i t)):=by rw [rt];exact ma
  have N:=full_point_normalization fa (A.branch_reads i m.1) (active_graph ma' ta graph)
  rw [fullMass_eq N.some ga]
  have order:=N.some.toPointNormalization.smooth_mass_eq (A.branch i) τ ta graph G (by rw [rt];exact ga.comp ma)
  simpa only [rt] using order
def branchPts (A:FullPointNormalization F p)(i:Fin A.atlas.size):Set ℂ:=rootDisc A.atlas.h (A.atlas.e i) \ {0}
theorem local_full_test (A:FullPointNormalization F p)(ag:AnalyticAt ℂ G p):
    ∃O:Set PhysPlane,IsOpen O ∧p∈O ∧ ∀χ:PhysPlane→ℝ≥0∞,support χ⊆O→
    fullTestedMass F G χ=χ p*(A.mass G:ℝ≥0∞)+
      ∑i,∑'t:branchPts A i,χ (A.branch i t.val)*((analyticOrderAt (G∘A.branch i) t.val).toNat:ℝ≥0∞):=by
  let e:=framedHomeo p A.dir A.nonzero
  have ctr:e (0,0)=p:=by change lineFrame p A.dir (0,0)=p;simp [lineFrame]
  have back:e.symm p=(0,0):=e.symm_apply_eq.mpr ctr.symm
  have inside:∀ᶠq in 𝓝 p,(e.symm q).2∈ball 0 A.atlas.R:=
    by
      have h:Tendsto (Prod.snd ∘ e.symm) (𝓝 p) (𝓝 (0:ℂ)):=by simpa only [comp_apply,back] using ((continuous_snd.comp e.symm.continuous).continuousAt (x:=p)).tendsto
      exact h.eventually (ball_mem_nhds _ A.atlas.Rpos)
  have whole:=A.complete_germ (fun _=>univ) (fun _=>univ_mem)
  obtain ⟨O,sub,op,mem⟩:=_root_.mem_nhds_iff.mp ((whole.and inside).and (A.analytic.eventually_analyticAt.and ag.eventually_analyticAt))
  refine ⟨O,op,mem,?_⟩;intro χ sup
  let φ:(Σi,branchPts A i)→PhysPlane:=fun s=>A.branch s.1 s.2.val
  have inj:Injective φ:=by
    rintro ⟨i,t⟩ ⟨j,u⟩ h;obtain ⟨rfl,tu⟩:=A.separated t.property u.property h
    obtain rfl:=Subtype.ext tu;rfl
  let f(q:PhysPlane):ℝ≥0∞:=if q=p then 0 else χ q*(fullMass F G q:ℝ≥0∞)
  have nz:support f⊆range φ:=by
    intro q fq
    have qp:q≠p:=by rintro rfl;exact fq (if_pos rfl)
    have non:χ q*(fullMass F G q:ℝ≥0∞)≠0:=by simpa [mem_support,f,qp] using fq
    have o:=sub (sup (fun ch=>non (by rw [ch,zero_mul])))
    have z:F q=0:=by by_contra no;exact non (by rw [fullMass_off no];simp)
    obtain pq|⟨i,t,tm,_,hit⟩:=o.1.1 z
    · exact (qp pq).elim
    · exact ⟨⟨i,t,tm⟩,hit⟩
  have atφ(i)(t:branchPts A i):f (φ ⟨i,t⟩)=χ (A.branch i t.val)*((analyticOrderAt (G∘A.branch i) t.val).toNat:ℝ≥0∞):=by
    change (if A.branch i t.val=p then 0 else χ (A.branch i t.val)*(fullMass F G (A.branch i t.val):ℝ≥0∞))=_
    rw [if_neg (A.br_ne i (show t.val≠0 from t.property.2))]
    by_cases zero:χ (A.branch i t.val)=0
    · simp only [zero,zero_mul]
    · have o:=sub (sup zero)
      have re:e.symm (A.branch i t.val)=A.atlas.φ i t.val:=e.symm_apply_apply _
      rw [A.offcenter_order i t.property (re ▸ o.1.2) o.2.1 o.2.2]
  unfold fullTestedMass
  rw [ENNReal.tsum_eq_add_tsum_ite p,fullMass_eq A ag]
  congr 1
  trans ∑'q,f q
  · apply tsum_congr;intro q;by_cases h:q=p <;>simp [f,h]
  rw [←inj.tsum_eq nz,ENNReal.tsum_sigma',tsum_fintype]
  exact Finset.sum_congr rfl (fun i _=>tsum_congr (atφ i))
end EAC.ResultI.Weighted15.Divisor16
end
