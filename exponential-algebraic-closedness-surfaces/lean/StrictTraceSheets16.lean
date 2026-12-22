module
public import StrictTraceBase16
public import StrictRootBank14
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Trace16
open Normal14
variable {d n:ℕ}
theorem generic_root_bank (p : Polynomial (BP d)) (u : Vec d)
    (pos : p.natDegree ≠ 0) (degree : (spec p u).natDegree = p.natDegree)
    (simple : ∀ t, (spec p u).eval t = 0 → (spec p u).derivative.eval t ≠ 0) :
    ∃ (J : Finset ℂ) (s : ↥J → Vec d → ℂ), (∀ i, s i u = i.val) ∧
      ∀ᶠ v in 𝓝 u, (∀ i, AnalyticAt ℂ (s i) v) ∧ Function.Injective (fun i => s i v) ∧
        ∀ t, (spec p v).eval t = 0 ↔ ∃ i, s i v = t := by
  classical
  let q := spec p u
  have qn : q ≠ 0 := fun h => pos (degree.symm.trans (show q.natDegree = 0 by rw [h,natDegree_zero]))
  let J := q.roots.toFinset
  have count : Fintype.card J = p.natDegree := by
    simpa [J] using (simple_roots_card qn simple).trans degree
  have one (i : J) : ∃ g : Vec d → ℂ, AnalyticAt ℂ g u ∧ g u = i.val ∧
      ∀ᶠ v in 𝓝 u, (spec p v).eval (g v) = 0 := by
    have hr : q.eval i.val = 0 := (mem_roots qn).mp (Multiset.mem_toFinset.mp i.2)
    obtain ⟨g,an,e,sol,_⟩ := analytic_simple_branch (analytic_height p (u,i.val)) hr
      (q.hasDerivAt i.val) (simple _ hr)
    exact ⟨g,an,e,sol⟩
  choose s an eq sol using one
  have separated (i j : J) : ∀ᶠ v in 𝓝 u, s i v = s j v → i=j := by
    by_cases same : i=j
    · exact .of_forall fun _ _ => same
    · have nz : s i u ≠ s j u := (eq i ▸ eq j ▸ Subtype.coe_ne_coe.mpr same)
      have ct := ((an i).continuousAt.sub (an j).continuousAt).eventually_ne (sub_ne_zero.mpr nz)
      exact ct.mono (fun _ ne h => (ne (sub_eq_zero.mpr h)).elim)
  have lc : MvPolynomial.eval u p.leadingCoeff ≠ 0 := by
    have non := leadingCoeff_ne_zero.mpr qn
    rw [← coeff_natDegree,show q.natDegree = p.natDegree from degree] at non
    simpa only [q,spec,coeff_map,coeff_natDegree] using non
  have nonloc := (polynomial_analytic p.leadingCoeff u).continuousAt.eventually_ne lc
  refine ⟨J,s,eq,?_⟩
  filter_upwards [eventually_all.mpr (fun i => (an i).eventually_analyticAt),eventually_all.mpr sol,
    eventually_all.mpr (fun i => eventually_all.mpr (separated i)),nonloc] with v ana rel inj nz
  refine ⟨ana,fun _ _ => inj _ _,fun t => ⟨?_,?_⟩⟩
  · intro rt
    let T := spec p v
    have degT : T.natDegree = p.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ nz
    have non : T ≠ 0 := fun h => pos (degT.symm.trans (show T.natDegree = 0 by rw [h,natDegree_zero]))
    let M := Finset.univ.image (fun i : J => s i v)
    have included : M ⊆ T.roots.toFinset := by
      intro x h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact Multiset.mem_toFinset.mpr ((mem_roots non).mpr (rel i))
    have cnt : M.card = p.natDegree := by
      rw [Finset.card_image_of_injective _ (fun _ _ => inj _ _),Finset.card_univ,count]
    have all : M = T.roots.toFinset := Finset.eq_of_subset_of_card_le included (by
      rw [cnt,← degT]
      exact (Multiset.toFinset_card_le _).trans T.card_roots')
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp (show t ∈ M from all ▸ Multiset.mem_toFinset.mpr ((mem_roots non).mpr rt))
    exact ⟨i,h⟩
  · rintro ⟨i,rfl⟩
    exact rel i

def roots (p:Polynomial (BP d)) (x:Vec d):Finset ℂ:=(spec p x).roots.toFinset
def realizes (p:Polynomial (BP d)) (x:Vec d) (z:ℂ) (g:Vec d→ℂ):Prop:=
  AnalyticAt ℂ g x ∧ g x=z ∧ (∀ᶠ u in 𝓝 x,height p (u,g u)=0) ∧
    ∀ᶠ w in 𝓝 (x,z),height p w=0→g w.1=w.2
def rootSheet (p:Polynomial (BP d)) (x:Vec d) (z:ℂ):Vec d→ℂ:=
  if h:∃g,realizes p x z g then h.choose else fun _=>z
theorem rootSheet_spec (p:Polynomial (BP d)) {x:Vec d} {z:ℂ}
    (root:(spec p x).eval z=0) (simple:(spec p x).derivative.eval z≠0):
    realizes p x z (rootSheet p x z):=by
  have ex:∃g,realizes p x z g:=analytic_simple_branch (analytic_height p _) root ((spec p x).hasDerivAt z) simple
  rw [rootSheet,dite_eq_left ex];exact ex.choose_spec
theorem canonical_germ (p:Polynomial (BP d)) {x:Vec d} {s:Vec d→ℂ}
    (ct:ContinuousAt s x) (van:∀ᶠ y in 𝓝 x,height p (y,s y)=0)
    (simple:(spec p x).derivative.eval (s x)≠0):rootSheet p x (s x)=ᶠ[𝓝 x] s:=by
  have h:=rootSheet_spec p van.self_of_nhds simple
  have near:=((continuousAt_id.prodMk ct).tendsto.eventually h.2.2.2)
  filter_upwards [near,van] with y hy hz;exact hy hz

/-- Evaluating any germ-local branch functional against the finite fibre is
locally a fixed finite sum, without globally enumerating or ordering sheets. -/
theorem local_trace {F:Type} [AddCommMonoid F] (p:Polynomial (BP d)) (mon:p.Monic) (deg:0<p.natDegree)
    (G:Vec d→(Vec d→ℂ)→F) (locality:∀x s t,s=ᶠ[𝓝 x] t→G x s=G x t)
    (U:Set (Vec d)) (op:IsOpen U) (simple:∀x∈U,∀z,(spec p x).eval z=0→(spec p x).derivative.eval z≠0)
    (x:Vec d) (hx:x∈U):∃(J:Finset ℂ)(s:↥J→Vec d→ℂ),(∀i,s i x=i.val) ∧
      ∀ᶠ y in 𝓝 x, (∀i,AnalyticAt ℂ (s i) y) ∧
      ((roots p y)=(Finset.univ.image (fun i=>s i y))) ∧ Function.Injective (fun i=>s i y) ∧
      (∀i,rootSheet p y (s i y)=ᶠ[𝓝 y] s i) ∧
      (∑z∈roots p y,G y (rootSheet p y z))=∑i,G y (s i):=by
  have degree (v:Vec d):(spec p v).natDegree=p.natDegree:=natDegree_map_of_leadingCoeff_ne_zero _ (by rw [mon.leadingCoeff,map_one];exact one_ne_zero)
  obtain ⟨J,s,eq,hs⟩:=generic_root_bank p x deg.ne' (degree x) (simple x hx)
  refine ⟨J,s,eq,?_⟩
  filter_upwards [hs,hs.eventually_nhds,op.mem_nhds hx] with y prop around yu
  obtain ⟨an,inj,all⟩:=prop
  have rootsEq:roots p y=Finset.univ.image (fun i=>s i y):=by
    ext z;rw [roots,Multiset.mem_toFinset,mem_roots (show spec p y ≠ 0 from (mon.map _).ne_zero),Finset.mem_image]
    simpa using all z
  have cg (i:J):rootSheet p y (s i y)=ᶠ[𝓝 y] s i:=by
    apply canonical_germ p (an i).continuousAt
      (around.mono fun v hv=>(hv.2.2 (s i v)).2 ⟨i,rfl⟩)
      (simple _ yu _ ((all _).2 ⟨i,rfl⟩))
  refine ⟨an,rootsEq,inj,cg,?_⟩
  rw [rootsEq,Finset.sum_image fun a _ b _ e=>inj e]
  exact Finset.sum_congr rfl fun i _=>locality _ _ _ (cg i)
end EAC.ResultI.StrictCone.Trace16
end
