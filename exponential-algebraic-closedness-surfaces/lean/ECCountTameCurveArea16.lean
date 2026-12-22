module
public import ECCountTameReadout16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal Function
namespace EAC.ResultI.Weighted15
open EAC.ResultI.Count Count.HP Count.HP.Local Phase15 EACJensen16 EACJensen16.Raw16
variable {m p:ℕ}
structure CurveParts {I:Type}(root:Vec m→Prop)(χ:I→ℂ→Vec m)(Ω s:I→Set ℂ):Prop where
  op:∀i,IsOpen (Ω i)
  mes:∀i,MeasurableSet (s i)
  sub:∀i,s i⊆Ω i
  inj:∀i,InjOn (χ i) (s i)
  dis:Pairwise (Disjoint on (fun i=>χ i '' s i))
  sheet:∀i,∀v∈s i,∃j:Fin m,(χ i v) j=v ∧ root (χ i v) ∧
    ∀ᶠx in 𝓝 (χ i v),root x→x=χ i (x j)

/-- Count the area of all regular pieces by one parameter-uniform finite
format. On a normalized branch the ambient graph identity is needed only
locally at each represented smooth point. -/
theorem readout_area {R:CR p→CR m→Prop}(fmt:codedFibres R):
    ∃B:ℕ,∀{I:Type}[Countable I](root:Vec m→Prop)(χ:I→ℂ→Vec m)(Ω s:I→Set ℂ)
      (C:CurveParts root χ Ω s)(φ:Vec m→ℂ)(u:ℂ→CR p),
      (∀i,∀v∈s i,∀ᶠx in 𝓝 (χ i v),∀t,R (u t) (encode x)↔root x ∧ φ x=t)→
      (∀i,ContDiffOn ℝ 1 (φ∘χ i) (Ω i))→∀T:Set ℂ,MeasurableSet T→
      (∀i,MapsTo (φ∘χ i) (s i) T)→
      (∑'i,∫⁻v in s i,ENNReal.ofReal |(fderiv ℝ (φ∘χ i) v).det|)≤B*volume T:=by
  classical
  obtain ⟨B,bound⟩:=tame_atlas_area (volume:Measure ℂ) fmt
  refine ⟨B,?_⟩;intro I inst root χ Ω s C φ u ht sm T mt toT
  let χ':=fun i=>encode ∘ χ i
  let φ':=φ ∘ decode
  have eq(i):φ'∘χ' i=φ∘χ i:=by funext z;simp [χ',φ',Function.comp_def]
  have einj:Function.Injective (encode (m:=m)):=fun _ _ h=>by simpa only [decoded] using congrArg decode h
  have cinj(i):InjOn (χ' i) (s i):=fun _ hp _ hq e=>C.inj i hp hq (einj e)
  have dis:Pairwise (Disjoint on (fun i=>χ' i '' s i)):=by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
    exact Set.disjoint_left.mp (C.dis ne) ⟨a,ha,rfl⟩ ⟨b,hb,einj eq⟩
  have iso(i)(z)(hz:z∈s i)(nd:(fderiv ℝ (φ'∘χ' i) z).det≠0):isoF R (u (φ' (χ' i z))) (χ' i z):=by
    obtain ⟨j,l,rv,near⟩:=C.sheet i z hz
    let a:CR m→ℂ:=fun w=>decode w j
    have av:a (χ' i z)=z:=by simpa [a,χ'] using l
    have ec:Continuous a:=(continuous_apply j).comp code_cont
    have dt:Tendsto (decode (m:=m)) (𝓝 (χ' i z)) (𝓝 (χ i z)):=by simpa only [χ',Function.comp_apply,decoded] using (code_cont.continuousAt (x:=χ' i z)).tendsto
    have sm':ContDiffAt ℝ 1 (φ'∘χ' i) z:=(eq i).symm ▸ (sm i).contDiffAt ((C.op i).mem_nhds (C.sub i hz))
    apply regular_fibre_iso (f:=φ'∘χ' i) (χ:=χ' i) a av ec.continuousAt _ _ sm' nd
    · exact ((ht i z hz).self_of_nhds _).mpr ⟨rv,congrFun (eq i).symm z⟩
    · filter_upwards [dt.eventually near,dt.eventually (ht i z hz)] with x hx hr hit
      rw [encoded_decode] at hr
      obtain ⟨rr,ph⟩:=(hr _).mp hit
      have e:=hx rr
      have jx:x=χ' i (a x):=(encoded_decode x).symm.trans (congrArg encode e)
      exact ⟨jx,(congrFun (eq i) (a x)).trans (((congrArg φ e).symm).trans ph)⟩
  have h:=bound Ω s χ' φ' u C.op C.mes C.sub (fun i=>(eq i).symm ▸ sm i) cinj dis iso T mt (fun i=>(eq i).symm ▸ toT i)
  simpa only [eq] using h
end EAC.ResultI.Weighted15
end


