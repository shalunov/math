module
public import StrictWallScale16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
open Newton Kummer EAC.ResultI.Toric16.Cauchy
variable {d:ℕ} {J:Type} [Fintype J] [Nonempty J]
def centre (c:ℂ):Vec (d+1):=Fin.cons c (0:Vec d)
def zoom (r:ℝ) (z:Vec (d+1)):Vec (d+1):=Fin.cons (z 0) ((r:ℂ) • Fin.tail z)
theorem zoom_an (r:ℝ) (x:Vec (d+1)):AnalyticAt ℂ (zoom r) x:=by
  apply analyticAt_pi_iff.mpr;intro k;cases k using Fin.cases with
  | zero=>exact analyticAt_pi_iff.mp (show AnalyticAt ℂ (id:Vec (d+1)→_) x from analyticAt_id) 0
  | succ k=>exact analyticAt_const.mul (analyticAt_pi_iff.mp (show AnalyticAt ℂ (id:Vec (d+1)→_) x from analyticAt_id) k.succ)
theorem zoom_centre (r:ℝ) (c:ℂ):zoom r (centre (d:=d) c)=centre c:=by funext i;cases i using Fin.cases <;>simp [zoom,centre,Fin.tail]
theorem tail_an (x:Vec (d+1)):AnalyticAt ℂ (Fin.tail (α:=fun _:Fin (d+1)=>ℂ)) x:=
  analyticAt_pi_iff.mpr (fun i=>analyticAt_pi_iff.mp (show AnalyticAt ℂ (id:Vec (d+1)→_) x from analyticAt_id) i.succ)
theorem mon_congr {f g:Vec d→ℂ} (e:f=ᶠ[𝓝 0]g) (hm:IsMonomial g):IsMonomial f:=by
  obtain ⟨a,u,au,nu,eq⟩:=hm;exact ⟨a,u,au,nu,e.trans eq⟩
theorem mon_const {c:ℂ} (n:c≠0):IsMonomial (fun _:Vec d=>c):=
  ⟨0,fun _=>c,analyticAt_const,n,Eventually.of_forall (by simp [monom])⟩
theorem mon_prod (f:J→Vec d→ℂ) (mon:∀j,IsMonomial (f j)):
    IsMonomial (fun z=>∏j,f j z):=by
  classical
  suffices ∀S:Finset J,IsMonomial (fun z=>∏j∈S,f j z) from this _
  intro S;induction S using Finset.induction_on with
  | empty=>simpa using (mon_const (d:=d) (c:=(1:ℂ)) one_ne_zero)
  | @insert i S ni ih=>simpa [Finset.prod_insert ni] using mon_mul (mon i) ih

theorem germ_bank {I:Type*} (F:Ultrafilter I) (x:I→Vec (d+1)) (c:ℂ)
    (xc:Tendsto x F (𝓝 (centre c))) (g:J→Vec d→ℂ) (ag:∀j,AnalyticAt ℂ (g j) 0)
    (gaps:∀i j,i≠j→IsMonomial (fun z=>g i z-g j z)) (root:∃j,g j 0=c):
    ∃h:Vec (d+1)→Vec (d+1),h 0=centre c ∧ AnalyticAt ℂ h 0 ∧
      (∀j,IsMonomial (wall g j ∘ h)) ∧ (∀a:Fin d→ℕ,IsMonomial (fun t=>monom a (Fin.tail (h t)))) ∧
      ∃v:I→Vec (d+1),Tendsto v F (𝓝 0) ∧ (h∘v)=ᶠ[F]x:=by
  obtain ⟨r,rp,a,an,fac⟩:=scale_walls g ag gaps
  let G (i:J) (z:Vec d):=g i ((r:ℂ) • z)
  let z:=zoom r⁻¹ ∘ x
  have lim:Tendsto z F (𝓝 (centre c)):=by simpa only [zoom_centre] using (zoom_an r⁻¹ (centre c)).continuousAt.tendsto.comp xc
  obtain ⟨j,rj⟩:=root
  have zeroj:G j 0=c:=by simp [G,rj]
  have tc:Fin.tail (centre (d:=d) c)=(0:Vec d):=by funext i;rfl
  have xc0:Tendsto (fun y:Vec (d+1)=>y 0-G j (Fin.tail y)) (𝓝 (centre c)) (𝓝 0):=by
    have ac:ContinuousAt (G j) (Fin.tail (centre c)):=by rw [tc];exact (an j 0 (fun _=>by simp)).continuousAt
    have s:=(continuous_apply (0:Fin (d+1)) (A:=fun _=>ℂ)).continuousAt.sub (ac.comp (tail_an _).continuousAt)
    change Tendsto ((fun p:Vec (d+1)=>p 0)-G j∘Fin.tail) _ _
    convert s.tendsto using 2;change 0=centre c 0-G j (Fin.tail (centre (d:=d) c));rw [tc,zeroj];simp [centre]
  have tail0:Tendsto (Fin.tail (α:=fun _:Fin (d+1)=>ℂ)) (𝓝 (centre c)) (𝓝 (0:Vec d)):=by rw [←tc];exact (tail_an (centre c)).continuousAt.tendsto
  have near:∀ᶠ y:Vec (d+1) in 𝓝 (centre c),Fin.tail y∈cube d ∧ ∃k,‖y 0-G k (Fin.tail y)‖≤1:=by
    filter_upwards [xc0.eventually (ball_mem_nhds (0:ℂ) zero_lt_one),tail0.eventually (ball_mem_nhds (0:Vec d) zero_lt_one)] with v he hv
    exact ⟨fun i=>((pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hv) i).le,j,(mem_ball_zero_iff.mp he).le⟩
  obtain ⟨U,sub,op,cp⟩:=_root_.mem_nhds_iff.mp (show {y:Vec (d+1)|Fin.tail y∈cube d ∧ ∃k,‖y 0-G k (Fin.tail y)‖≤1}∈𝓝 (centre c) from near)
  obtain ⟨h,h0,ah,marks,old,v,tv,id⟩:=resolved_walls F z (centre c) lim G a an fac U op cp (fun _ h=>sub h)
  refine ⟨zoom r∘h,(congrArg (zoom r) h0).trans (zoom_centre _ _),(zoom_an r _).comp ah,marks,?_,v,tv,?_⟩
  · intro e
    let k:=monom e (fun _=>(r:ℂ))
    have non:k≠0:=monom_live _ (fun _=>Complex.ofReal_ne_zero.mpr rp.ne')
    apply mon_congr _ (mon_mul (mon_const non) (old e))
    exact Eventually.of_forall (fun t=>scalar_prefix e _ (Fin.tail (h t)))
  filter_upwards [id] with i ei
  change h (v i)=z i at ei;change zoom r (h (v i))=x i;rw [ei]
  funext j;cases j using Fin.cases with
  | zero=>rfl
  | succ j=>change (r:ℂ)*(↑r⁻¹*(x i j.succ))=_;push_cast;field_simp [Complex.ofReal_ne_zero.mpr rp.ne']

end EAC.ResultI.Toric16.Blow
end
