module
public import StrictMeromorphicChart15
public import StrictExponentialSheet15
@[expose] public section
noncomputable section
open Set Filter Topology Module MvPolynomial
namespace EAC.ResultI.StrictCone.Freeze15.Hol
variable {d h:ℕ} (p:Vec d)
theorem ofHol_const (c:ℂ):ofHol p (fun _=>c) analyticAt_const=algebraMap ℂ (M p) c:=
  (IsScalarTower.algebraMap_apply ℂ (R p) (M p) c).symm
theorem ofHol_add {f g:Vec d→ℂ} (a:AnalyticAt ℂ f p) (b:AnalyticAt ℂ g p):
    ofHol p (fun x=>f x+g x) (a.fun_add b)=ofHol p f a+ofHol p g b:=map_add (algebraMap (R p) (M p)) (germ p _ a) (germ p _ b)
theorem ofHol_mul {f g:Vec d→ℂ} (a:AnalyticAt ℂ f p) (b:AnalyticAt ℂ g p):
    ofHol p (fun x=>f x*g x) (a.fun_mul b)=ofHol p f a*ofHol p g b:=map_mul (algebraMap (R p) (M p)) (germ p _ a) (germ p _ b)

variable {ι:Type}
theorem eval_germ (X:ι→Vec d→ℂ) (an:∀i,AnalyticAt ℂ (X i) p) (P:MvPolynomial ι ℂ):
    ∃a:AnalyticAt ℂ (fun x=>eval (fun i=>X i x) P) p,
      ofHol p _ a=aeval (fun i=>ofHol p (X i) (an i)) P:=by
  induction P using MvPolynomial.induction_on with
  | C c=>simp only [eval_C,aeval_C]; exact ⟨analyticAt_const,ofHol_const p c⟩
  | add P Q hp hq=>
    obtain ⟨ap,ep⟩:=hp;obtain ⟨aq,eq⟩:=hq
    simp only [map_add];exact ⟨ap.fun_add aq,(ofHol_add p ap aq).trans (congrArg₂ (·+·) ep eq)⟩
  | mul_X P j h=>
    obtain ⟨a,e⟩:=h
    simp only [map_mul,eval_X,aeval_X]
    exact ⟨a.fun_mul (an j),(ofHol_mul p a (an j)).trans (congrArg (·*ofHol p _ (an j)) e)⟩
theorem independent_coordinates:AlgebraicIndependent ℂ (coor p):=by
  apply algebraicIndependent_iff.mpr;intro P zero
  let f (i:Fin d):Vec d→ℂ:=ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin d=>ℂ) i
  have a (i:Fin d) (b:Vec d):AnalyticAt ℂ (f i) b:=(ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin d=>ℂ) i).analyticAt b
  have ha (b:Vec d):=eval_germ b f (fun i=>a i b) P
  have e:ofHol p (fun x=>eval x P) (ha p).choose=ofHol p (fun _=>0) analyticAt_const:=
    (ha p).choose_spec.trans (zero.trans (map_zero (algebraMap (R p) (M p))).symm)
  have glob:AnalyticOnNhd ℂ (fun x:Vec d=>eval x P) univ:=fun b _=>(ha b).choose
  have he:=glob.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ (mem_univ p) ((eq_ofHol p).mp e)
  exact MvPolynomial.funext fun b=>by rw [map_zero];exact he (mem_univ b)

instance : CharZero (M p):=⟨fun a b e=>Nat.cast_injective (R:=ℂ) ((algebraMap ℂ (M p)).injective (by simpa only [map_natCast] using e))⟩

variable {K:Type} [Field K] [Algebra ℂ K] [CharZero K] [Algebra K (M p)] [IsScalarTower ℂ K (M p)]
/-- On every honest algebraic sheet, the exponentials of its integral-free
phase functions are algebraically independent over its actual function
field. All partials and meromorphic rings are constructed. -/
theorem exponential_chart (q:Fin d→K) (coord:∀i,algebraMap K (M p) (q i)=coor p i)
    (degree:Algebra.trdeg ℂ K≤d)
    (z:Fin h→K) (f:Fin h→Vec d→ℂ) (an:∀i,AnalyticAt ℂ (f i) p)
    (realize:∀i,algebraMap K (M p) (z i)=ofHol p (f i) (an i))
    (free:∀r:Row h,r≠0→Transcendental ℂ (phase r z)):
    AlgebraicIndependent K (fun i=>ofHol p (fun x=>Complex.exp (f i x)) (an i).cexp):=by
  have ind:AlgebraicIndependent ℂ q:=by
    apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℂ K (M p))
    convert independent_coordinates p using 1
    exact funext coord
  have basis:=ind.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using degree)
  have sp:(geom K).Spanning (range q):=AlgebraicIndependent.matroid_spanning_iff.mpr basis.isAlgebraic
  apply sheet_algebraic_independence q (fun x=>sp.closure_eq ▸ (show x∈(geom K).E by simp [geom])) (fun i=>δ p (axis i))
    (fun i j=>coord j ▸ δ_coor p i j) z _ (fun i=>exp_ne_zero p (an i)) free
  intro i j;rw [realize];exact exp_partial p _ (an j)

end EAC.ResultI.StrictCone.Freeze15.Hol
end
