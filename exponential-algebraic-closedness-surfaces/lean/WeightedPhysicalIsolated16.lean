module
public import WeightedActualPitchMass16
public import WeightedPhysicalRootGrid16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16 EACJensen16.Raw16 Phase15 Count.HP
theorem positive_isolated {F G:Plane→ℂ}{p:Plane}(A:FullPointNormalization F p)(ag:AnalyticAt ℂ G p)(zero:G p=0)
    (iso:∀ᶠu in 𝓝 p,F u=0→G u=0→u=p):0<fullMass F G p:=by
  let i:Fin A.atlas.size:=⟨0,A.atlas.nonempty⟩
  let φ:=A.branch i
  let h:=G∘φ
  have ctr:φ 0=p:=A.br0 i
  have zm:(0:ℂ)∈rootDisc A.atlas.h (A.atlas.e i):=mem_ball_self (Real.exp_pos _)
  have aa:=A.analytic_br i 0 zm
  have az:AnalyticAt ℂ h 0:=ag.comp_of_eq aa ctr
  have hz:h 0=0:=by change G (φ 0)=0;rw [ctr,zero]
  have non:analyticOrderAt h 0≠⊤:=by
    intro e
    have tend:Tendsto φ (𝓝 0) (𝓝 p):=ctr ▸ aa.continuousAt
    have loc:∀ᶠz in 𝓝 (0:ℂ),φ z=p:=by
      filter_upwards [tend.eventually iso,analyticOrderAt_eq_top.mp e,isOpen_ball.mem_nhds zm] with z eq gz md
      exact eq (A.branch_reads i md) gz
    obtain ⟨z,eq,ne⟩:=(loc.filter_mono (nhdsWithin_le_nhds (s:=({0}:Set ℂ)ᶜ)) |>.and self_mem_nhdsWithin).exists
    have v:=congrArg Prod.fst ((framedHomeo p A.dir A.nonzero).injective (show φ z=φ 0 from eq.trans ctr.symm))
    change (0:ℂ)+z^(A.atlas.e i)=0+(0:ℂ)^(A.atlas.e i) at v
    exact pow_ne_zero _ (show z≠0 from ne) ((add_left_cancel v).trans (zero_pow (A.atlas.epos i).ne'))
  obtain ⟨m,ord⟩:=ENat.ne_top_iff_exists.mp non
  have pos:0<m:=by
    by_contra! nn
    obtain rfl:m=0:=by omega
    exact az.analyticOrderAt_eq_zero.mp (by simpa using ord.symm) hz
  rw [fullMass_eq A ag];apply lt_of_lt_of_le _ (Finset.single_le_sum (f:=fun j=>(analyticOrderAt (G∘A.branch j) 0).toNat) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i))
  change 0<(analyticOrderAt h 0).toNat;rw [←ord];simpa
theorem full_mass_card {F G:Plane→ℂ}{S:Set Plane}{k:ℕ}
    (pos:∀p∈S,0<fullMass F G p)(pay:∀T:Finset Plane,(T:Set Plane)⊆S→∑p∈T,fullMass F G p≤k):
    ∃E:Finset Plane,(E:Set Plane)=S∧E.card≤k:=by
  have bound(T:Finset Plane)(sub:(T:Set Plane)⊆S):T.card≤k:=by
    calc _=∑_p∈T,1:=by simp
         _≤∑p∈T,fullMass F G p:=Finset.sum_le_sum (fun p m=>pos p (sub m))
         _≤_:=pay T sub
  have fin:S.Finite:=Local.Real14.Pfaff.finiteOfSize (P:=fun p=>p∈S) (fun T s=>bound T (fun p=>s p))
  exact ⟨fin.toFinset,fin.coe_toFinset,bound _ fin.coe_toFinset.subset⟩
end EAC.ResultI.Weighted15.Divisor16
end
