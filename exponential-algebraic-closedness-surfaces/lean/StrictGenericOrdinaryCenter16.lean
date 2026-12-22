module
public import StrictPoleAndRealTests16
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Normal14 Freeze15 Freeze15.Hol Freeze15.Rows Phase15
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
set_option maxHeartbeats 700000

theorem OrdinaryLift.real_tests (L:OrdinaryLift V W X):
    ∃r:ℝ,0<r ∧
      (∀q:Row n,AnalyticOnNhd ℝ (fun w=>(wt q (L.leading w):ℂ)) (Metric.ball L.v r)) ∧
      (∀q:{q:Row n//¬L.identical q},¬((fun w=>(wt q.val (L.leading w):ℂ))=ᶠ[𝓝 L.v]fun _=>0)) ∧
      ∀b∈Metric.ball L.v r,(∀q:{q:Row n//¬L.identical q},(wt q.val (L.leading b):ℂ)≠0) →
        ∀q:Row n,wt q (L.leading b)=0 ↔ L.identical q:=by
  obtain ⟨r,rp,an⟩:=L.analytic_leading
  refine ⟨r,rp,an,fun q eq=>q.property (eq.mono (fun w h=>Complex.ofReal_eq_zero.mp h)),fun b hb clean q=>?_⟩
  constructor
  · intro eq;by_contra nv
    exact clean ⟨q,nv⟩ (Complex.ofReal_eq_zero.mpr eq)
  intro idn
  have zero:(fun w=>(wt q (L.leading w):ℂ))=ᶠ[𝓝 L.v]fun _=>0:=idn.mono fun _ h=>Complex.ofReal_eq_zero.mpr h
  exact Complex.ofReal_eq_zero.mp ((an q).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected (Metric.mem_ball_self rp) zero hb)

theorem generic_ordinary_O1_O2 {R} (surf:Surface V) (model:FiberModel V R W) (L:OrdinaryLift V W X):
    ∃D:FullBlock L.physical (center L.v),Indep D.L ∧ actualBase V D.L=productBase (addClosure V) D.h ∧
      ∃τ:Vec 3→CoordRing (actualBase V D.L)→ₐ[ℂ]ℂ,
      (∀ᶠ z in 𝓝 (center L.v),z 0≠0→baseSlot _ (τ z)=Fin.append (L.physical z) (expo (addMap D.L (L.physical z)))) ∧
      ∃K:ℕ,∃j:{q:Row n//q∈outside D}→ℕ,(∀q,j q+1≤K) ∧
      ∀{J:Type} [Fintype J] (A Q:J→CoordRing (actualBase V D.L)),(∀i,Q i≠0)→
        ∀c:CoordRing (actualBase V D.L),c≠0→
          ∃k:J→ℤ,∃u:J→Vec 3→ℂ,∃ᶠ b in 𝓝 L.v,CoefficientsOn τ A Q c (center b) k u ∧
            (∀q:Row n,wt q (L.leading b)=0 ↔ L.identical q) ∧ ∀q:{q:Row n//q∈outside D},∃h,OrderUnit (fun z=>lin q.val (L.physical z)) (center b) (-((j q+1:ℕ):ℤ)) h:=by
  classical
  obtain ⟨D⟩:=full_block L.physical (center L.v)
  let B:=actualBase V D.L
  have prod:=L.chow_base surf model D
  have fac (z:Vec (n+D.h)) (hz:z∈B):firstBlock z∈addClosure V:=show z∈productBase (addClosure V) D.h from prod ▸ hz
  have ins {x:Vec n} (hx:x∈addClosure V) (y:Vec D.h):Fin.append x y∈B:=by
    change Fin.append x y∈actualBase V _;rw [prod];change firstBlock (Fin.append x y)∈addClosure V;rwa [first_append]
  obtain ⟨s,hs⟩:=(Pivot15.additive_prime surf.1.2.1).1
  let F (z:Vec 3):=Fin.append (L.physical z) (expo (addMap D.L (L.physical z)))
  let τ (z:Vec 3):CoordRing B→ₐ[ℂ]ℂ:=if e:F z∈B then atPoint B (F z) e else atPoint B _ (ins hs (fun _=>1))
  have actual:∀ᶠ z in 𝓝 (center L.v),z 0≠0→baseSlot B (τ z)=F z:=by
    filter_upwards [L.actual] with z on nz
    have hit:F z∈B:=ins (on nz) _
    funext i;simp [τ,dif_pos hit,baseSlot,atPoint_var]
  have non (q:Row n) (mem:q∈outside D):¬Removable (fun z=>lin q (L.physical z)) (center L.v):=by
    rintro ⟨f,a,e⟩
    have reg:RegularRow L.physical (center L.v) q:=⟨f,a,e.mono (fun z h nz=>(h nz).symm)⟩
    obtain ⟨i,io,ni⟩:=mem;exact ni ((D.complete q).mp reg i io)
  obtain ⟨r,rp,ar,nz,clean⟩:=L.real_tests
  obtain ⟨K,j,small,freq⟩:=common_O2_real_tests L.v L.physical L.poles _ non
    (fun (q:{q:Row n//¬L.identical q}) w=>(wt q.val (L.leading w):ℂ)) rp (fun q=>ar q.val) nz
  have improve:∀ᶠ b₀ in 𝓝 L.v,∃ᶠ b in 𝓝 b₀,
      (∀q:Row n,wt q (L.leading b)=0 ↔ L.identical q) ∧
      ∀q:{q:Row n//q∈outside D},∃u,OrderUnit (fun z=>lin q.val (L.physical z)) (center b) (-((j q+1:ℕ):ℤ)) u:=by
    filter_upwards [freq,(show ∀ᶠ b in 𝓝 L.v,b∈Metric.ball L.v r from Metric.ball_mem_nhds L.v rp).eventually_nhds] with b₀ atb ins
    exact (atb.and_eventually ins).mono fun b h=>⟨clean b h.2 h.1.1,h.1.2⟩
  refine ⟨D,D.rank,prod,τ,actual,K,j,small,?_⟩
  intro J inst A Q nq c nc
  choose U au agree using D.regular
  have all:=freeze_surface_rows surf D.L D.rank B fac τ L.v L.physical U L.poles au (by
    filter_upwards [actual,eventually_all.mpr agree] with z ac eq nz
    refine ⟨(ac nz).trans ?_,fun i=>eq i nz⟩
    unfold F;congr 1;funext i;rw [eq i nz];rfl) L.fixed_slice A Q nq c nc
  obtain ⟨k,u,op⟩:=all
  exact ⟨k,u,inter_near (op.mono fun _ h=>centers_cont.continuousAt.tendsto.eventually h) improve⟩
end EAC.ResultI.StrictCone.OrdLift16
end
