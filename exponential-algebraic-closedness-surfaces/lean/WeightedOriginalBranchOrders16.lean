module
public import WeightedFixedSliceRead16
public import WeightedGuardedPitch16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EAC EACJensen16 EACJensen16.Raw16 EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.Count.HP EAC.ResultI.StrictCone.Freeze15
variable {n b p:ℕ}{V:Set (Point n)}
theorem vecClock_analytic (z:ClockPlane):AnalyticAt ℂ vecClock z:=by
  apply AnalyticAt.pi;intro i;fin_cases i
  · exact analyticAt_fst
  · exact analyticAt_fst.comp analyticAt_snd
  · exact analyticAt_snd.comp analyticAt_snd
theorem joint_hol (w:WeightedContact V)(z:Vec 3)(nz:z 0≠0)(an:AnalyticAt ℂ w.s (unpack z)):
    AnalyticAt ℂ (jointPhysical w) z:=by
  have a:=an.comp (unpack_an z)
  have e:addMap w.H=(integralRows w.H).toContinuousLinearMap:=funext fun y=>(integralRows_apply w.H y).symm
  unfold jointPhysical restored;rw [e]
  apply (integralRows w.H).toContinuousLinearMap.analyticAt _ |>.comp
  apply AnalyticAt.pi;intro j
  exact ((analyticAt_pi_iff.mp a) j).div (((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin 3=>ℂ) 0).analyticAt _).pow _) (pow_ne_zero _ nz)
theorem fiberValue_analytic (f:Vec 3→Vec n)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)(q:Vec p)(t:ℂ)(P:MvPolynomial (Vars p 3 n b) ℂ)
    (z:Plane)(af:AnalyticAt ℂ f (vecClock (t,z))):AnalyticAt ℂ (fiberValue f H c a q t P) z:=by
  let v:=fun u:Plane=>vecClock (t,u)
  have va:AnalyticAt ℂ v z:=(vecClock_analytic (t,z)).comp (analyticAt_const.prod analyticAt_id)
  have aa:AnalyticAt ℂ (f ∘ v) z:=af.comp (f:=v) va
  apply analytic_eval_family _ P
  rintro (j|j|j|j)
  · exact analyticAt_const
  · exact (analyticAt_pi_iff.mp va) j
  · exact (analyticAt_pi_iff.mp aa) j
  · apply analyticAt_const.fun_mul;apply AnalyticAt.cexp
    apply AnalyticAt.fun_sub _ analyticAt_const
    exact Finset.univ.analyticAt_fun_sum (fun k _=>analyticAt_const.fun_mul ((analyticAt_pi_iff.mp aa) k))
/-- Germ-wise bound with actual normalized branches under one coded punctured
chart. Projection directions and simultaneous branch lists need not be definable. -/
def ClockOrderBound (B:ℕ)(f:Vec 3→Vec n)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)
    (F G:MvPolynomial (Vars p 3 n b) ℂ)(O:Set (Vec 3)):Prop:=
  ∀(t:ℂ)(q:Vec p)(J:Type)[Fintype J](x:J→Plane),Injective x→
    (∀j,O∈𝓝 (vecClock (t,x j)))→(∀j,∀ᶠz in 𝓝 (vecClock (t,x j)),cap 1 H c q f z)→
    (∀j,AnalyticAt ℂ f (vecClock (t,x j)))→
    (∀j,fiberValue f H c a q t F (x j)=0)→
    (∀j,¬fiberValue f H c a q t F=ᶠ[𝓝 (x j)] 0)→
    ∃v:J→Plane,∃nz:∀j,v j≠0,∃A:∀j,DiscAtlas (fiberValue f H c a q t F ∘ framedHomeo (x j) (v j) (nz j)) 0 0,
    ∀(I:Type)[Fintype I](slot:I ↪ Σj, Fin (A j).size)(m:I→ℕ),
      (∀i,0<m i)→(∀i,let j:=(slot i).1;analyticOrderAt ((fiberValue f H c a q t G) ∘
       clockChart (A j) (framedHomeo (x j) (v j) (nz j)) (slot i).2) 0=(m i:ℕ∞))→∑i,m i≤B
theorem clock_orders_on_chart (A:Set (Vec 3×Vec n))(ac:ComplexCode A)(f:Vec 3→Vec n)(O:Set (Vec 3))
    (hit:∀z∈O,∀v,(z,v)∈A ↔ v=f z)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)
    (F G:MvPolynomial (Vars p 3 n b) ℂ):∃B,ClockOrderBound B f H c a F G O:=by
  let a':=Fin.succ∘(Fin.succ∘a);let c':=Fin.succ∘(Fin.succ∘c)
  let P:=cutBundle (fixOld F) (MvPolynomial.rename upVar G)
  let R:=Raw16.raw A 1 H c' a' P
  obtain ⟨B,ord⟩:=normalized_format_bound (raw_coded A ac 1 H c' a' P)
  refine ⟨B,?_⟩
  intro t q J _ x di inter bd hol roots non
  let f0:=fiberValue f H c a q t F;let g0:=fiberValue f H c a q t G
  have fa(j):AnalyticAt ℂ f0 (x j):=fiberValue_analytic f H c a q t F _ (hol j)
  have ga(j):AnalyticAt ℂ g0 (x j):=fiberValue_analytic f H c a q t G _ (hol j)
  choose v nz atlas using fun j=>normalized_plane_germ (fa j) (roots j) (non j)
  let e:=fun j=>framedHomeo (x j) (v j) (nz j)
  let atlas':=fun j=>(atlas j).some
  have h0(j):e j (0,0)=x j:=by simp [e,framedHomeo,lineFrame]
  let pa:=fun s:ℂ=>encode (Fin.cons s (Fin.cons t q))
  have rawj(j):∀ᶠz in 𝓝 (t,e j (0,0)),∀s:ℂ,R (pa s) (clockCoder z) ↔ z.1=t ∧ f0 z.2=0 ∧ g0 z.2=s:=by
    rw [h0]
    filter_upwards [(vecClock.continuous.continuousAt (x:=(t,x j))).tendsto.eventually (inter_mem (inter j) (bd j))] with z hz s
    have cap':∀i,-Real.pi<(Raw16.shift H c' (Fin.cons s (Fin.cons t q)) (f (vecClock z)) i/1).im ∧ (Raw16.shift H c' (Fin.cons s (Fin.cons t q)) (f (vecClock z)) i/1).im≤Real.pi:=by simpa [c',cap,Raw16.shift] using hz.2
    exact (on_box f (vecClock z) (hit _ hz.1) (by decide:0<1) H c' a' P _ (by simpa only [Nat.cast_one] using cap')).trans (read_fixed f H c a q t s z F G)
  refine ⟨v,nz,atlas',?_⟩
  apply ord clockCoder pa t f0 g0 J e _ atlas' _ rawj
  · simpa only [h0] using di
  · intro j;exact (ga j).comp_of_eq (lineFrame_analytic _ _ _) (h0 j)
end EAC.ResultI.Weighted15.Divisor16
end
