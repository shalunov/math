module
public import StrictOrdinaryLift16
public import StrictWeightedO215
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.OrdLift16
open Return14 Normal14 Freeze15 Freeze15.Hol Freeze15.Rows Phase15
variable {n:ℕ} {V W:Set (Point n)} {X:Set (Vec n)}
set_option maxHeartbeats 700000

theorem OrdinaryLift.poles (L:OrdinaryLift V W X) (i:Fin n):
    FinitePole (fun z=>L.physical z i) (center L.v):=by
  refine ⟨L.m,fun u=>L.S u i,analyticAt_pi_iff.mp L.hol i,.of_forall fun z nt=>?_⟩
  change z 0^L.m*((z 0^L.m)⁻¹*L.S z i)=_;rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ nt),one_mul]

theorem OrdinaryLift.fixed_slice (L:OrdinaryLift V W X):
    ∃ᶠ t in 𝓝[≠](0:ℂ),
      (∀i,AnalyticAt ℂ (fun b=>L.physical (slice t b) i) (imagCenter L.v)) ∧
      (∀ᶠ b in 𝓝 (imagCenter L.v),L.physical (slice t b)∈addClosure V) ∧
      ∃q:Fin 2→MvPolynomial (Fin n) ℂ,∀i,(fun b=>eval (L.physical (slice t b)) (q i))=ᶠ[𝓝 (imagCenter L.v)](fun b=>b i):=by
  have an:=restrict_nearby_slices L.v _ L.hol.eventually_analyticAt
  have act:=restrict_nearby_slices L.v _ L.actual
  have co:=restrict_nearby_slices L.v _ L.coord
  apply Filter.Eventually.frequently
  filter_upwards [an,act,co,self_mem_nhdsWithin] with t at' ac pr nt
  have nz:t≠0:=nt
  refine ⟨fun i=>?_,ac.mono (fun b e=>e nt),fun i=>C (t^L.m)*rowPolynomial (L.A i),fun i=>?_⟩
  · have sl:AnalyticAt ℂ (slice t) (imagCenter L.v):=by
      apply AnalyticAt.pi;intro j;cases j using Fin.cases with
      | zero=>exact analyticAt_const
      | succ j=>exact (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin 2=>ℂ) j).analyticAt _
    change AnalyticAt ℂ (fun b=> (t^L.m)⁻¹*L.S (slice t b) i) _
    exact analyticAt_const.fun_mul ((analyticAt_pi_iff.mp at'.self_of_nhds i).comp sl)
  filter_upwards [pr] with b e
  change eval (L.physical (slice t b)) (C (t^L.m)*rowPolynomial (L.A i))=_
  rw [map_mul,eval_C,eval_row]
  have lin':lin (L.A i) (L.physical (slice t b))=(t^L.m)⁻¹*lin (L.A i) (L.S (slice t b)):=by
    have h:=congrFun ((integralRows L.A).map_smul ((t^L.m)⁻¹) (L.S (slice t b))) i
    change addMap L.A ((t^L.m)⁻¹ • L.S (slice t b)) i=((t^L.m)⁻¹ • addMap L.A (L.S (slice t b))) i
    simpa only [integralRows_apply] using h
  rw [lin',←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ nz),one_mul];exact congrFun e i

/-- Simultaneous O1 orders for every mixed Chow/exclusion record, and O2 poles
for all nonregular character rows, on ONE moving imaginary center of the ordinary
physical sheet. This uses the coordinate ring of the projection of the original V,
not the product as an assumed enlarged base. -/
theorem ordinary_O1_O2 {R} (surf:Surface V) (model:FiberModel V R W) (L:OrdinaryLift V W X):
    ∃D:FullBlock L.physical (center L.v),Indep D.L ∧ actualBase V D.L=productBase (addClosure V) D.h ∧
      ∃τ:Vec 3→CoordRing (actualBase V D.L)→ₐ[ℂ]ℂ,
      (∀ᶠ z in 𝓝 (center L.v),z 0≠0→baseSlot _ (τ z)=Fin.append (L.physical z) (expo (addMap D.L (L.physical z)))) ∧
      ∃K:ℕ,∃j:{q:Row n//q∈outside D}→ℕ,(∀q,j q+1≤K) ∧
      ∀{J:Type} [Fintype J] (A Q:J→CoordRing (actualBase V D.L)),(∀i,Q i≠0)→
        ∀c:CoordRing (actualBase V D.L),c≠0→
          ∃k:J→ℤ,∃u:J→Vec 3→ℂ,∃ᶠ b in 𝓝 L.v,CoefficientsOn τ A Q c (center b) k u ∧
            ∀q:{q:Row n//q∈outside D},∃h,OrderUnit (fun z=>lin q.val (L.physical z)) (center b) (-((j q+1:ℕ):ℤ)) h:=by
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
  obtain ⟨K,j,small,freq⟩:=common_O2_near L.v L.physical L.poles _ non
  refine ⟨D,D.rank,prod,τ,actual,K,j,small,?_⟩
  intro J inst A Q nq c nc
  choose U au agree using D.regular
  have all:=freeze_surface_rows surf D.L D.rank B fac τ L.v L.physical U L.poles au (by
    filter_upwards [actual,eventually_all.mpr agree] with z ac eq nz
    refine ⟨(ac nz).trans ?_,fun i=>eq i nz⟩
    unfold F;congr 1;funext i;rw [eq i nz];rfl) L.fixed_slice A Q nq c nc
  obtain ⟨k,u,op⟩:=all
  exact ⟨k,u,inter_near (op.mono fun _ h=>centers_cont.continuousAt.tendsto.eventually h) freq⟩
end EAC.ResultI.StrictCone.OrdLift16
end
