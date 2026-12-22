module
public import WeightedSimultaneousCosts16
public import WeightedDeepColumnCenters16
public import WeightedSurvivingCoefficient16
public import WeightedAnalyticCluster16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix Metric Real MeromorphicOn
open scoped Classical NNReal ENNReal
namespace EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b k:ℕ}{x y:Fin k→R}
def multi (B:DifferentialLeaf R)(z:Fin b→R)(off:Row b)(v:T B.L)(j:ℕ)(p:OldArc x y)(s:ℂ):ℂ:=
  Complex.exp (p.η s (weightArg z off))*p.scalar (displayTime B v) s^j
/-- All numerical inputs of the approximate-common-zero charge reduce to finitely
many old numerator/denominator bounds on the doubled graph, a linear size bound
for the original logarithms, and the free disc radius. The full old test and
jet guards are independent of the individual zero and of the clock. -/
theorem deep_cluster {N:ℕ}(B:DifferentialLeaf R)(z:Fin b→R)(W:R[X])(P G H:LaurentRing (T B.L) b)
    (off:Row b)(v:T B.L)(C₀ R₀:Fin (N+1)→LaurentRing (T B.L) b)
    (prior:PriorJet x y B z P W)(cc ck:R[X])(cn:cc≠0)(kn:ck≠0)
    (wr:∀p:OldArc x y,p.readC cc≠0→Mero.D (p.readM W)=1→
      valF B z P p=ᶠ[𝓝[≠] (0:ℂ)] (fun s=>multi B z off v (∑j:Fin (N+1),j.val) p s*actual (fun i=>valF B z (C₀ i) p) s))
    (center:∀p:OldArc x y,p.readC ck≠0→valF B z G p 0=0→
      ∀i,valF B z (C₀ i) p 0=valF B z (R₀ i) p 0*valF B z H p 0):
    ∃cut guard:R[X],cut≠0 ∧guard≠0 ∧∃m:ℕ,∃marks:Fin m→R[X]×R[X],∀H₀:ℝ,0≤H₀→
    ∃a>0,∃Q>0,∀ᶠD:ℝ in atTop,∀(p:OldArc x y)(r:ℝ≥0),exp (-D)≤(r:ℝ)→
      p.readC cut≠0→Mero.D (p.readM W)=1→exp (-D)≤‖p.readC guard‖→
      (∀i,‖p.readC (marks i).1‖≤exp D ∧ ‖p.readC (marks i).2‖≤exp D)→
      (∀s∈closedBall (0:ℂ) (2*r),∀i,‖p.η s (z i)‖≤H₀*D)→
      (∀s∈closedBall (0:ℂ) (2*r),∀c:R,AnalyticAt ℂ (fun w=>p.η w c) s)→
      (∀s∈closedBall (0:ℂ) (2*r),GoodAt B P p s D ∧ (∀i,GoodAt B (C₀ i) p s D) ∧
        ‖p.poly (displayTime B v).num s‖≤exp D ∧ exp (-D)≤‖p.poly (displayTime B v).den s‖)→
      (∀i,GoodAt B (R₀ i) p 0 D)→valF B z G p 0=0→‖valF B z H p 0‖≤exp (-Q*D)→
      ∃e∈Icc a (a+1),((N+1:ℕ):ℤ)≤∑ᶠs,divisor (valF B z P p) (closedBall 0 (exp (-e*D))) s:=by
  classical
  obtain ⟨j,jp,c,g,nn,gn,m,marks,high⟩:=survives B z P W prior
  obtain ⟨J,rfl⟩:=Nat.exists_eq_succ_of_ne_zero jp.ne'
  refine ⟨cc*(ck*c),g,mul_ne_zero cn (mul_ne_zero kn nn),gn,m,marks,?_⟩
  intro h hp
  obtain ⟨c₁,p₁,b₁⟩:=simultaneous_cost (x:=x) (y:=y) B z C₀ h hp
  obtain ⟨c₂,p₂,b₂⟩:=simultaneous_cost (x:=x) (y:=y) B z R₀ h hp
  obtain ⟨c₃,p₃,b₃⟩:=form_cost (x:=x) (y:=y) B z P h hp
  obtain ⟨c₄,p₄,b₄⟩:=multiplier_cost (x:=x) (y:=y) B z off v (∑j:Fin (N+1),j.val) h hp
  obtain ⟨c₅,p₅,b₅⟩:=derivatives_cost c₁ N
  obtain ⟨c₆,p₆,b₆⟩:=high h hp
  let c₇:=c₃+c₄+c₅+c₆
  obtain ⟨a,ap,Q,qp,cb⟩:=EACJensen16.analytic_cluster N J c₇ (by dsimp [c₇];positivity)
  refine ⟨a,ap,Q+c₂,by positivity,?_⟩
  filter_upwards [b₁,b₂,b₃,b₄,b₅,b₆,cb,eventually_gt_atTop (0:ℝ)] with D b₁ b₂ b₃ b₄ b₅ b₆ cb hd
  intro p r rr cle fr gsafe marksafe size hol good rg gz small
  rw [map_mul,map_mul] at cle
  have c₁':=left_ne_zero_of_mul cle
  have c₂':=left_ne_zero_of_mul (right_ne_zero_of_mul cle)
  have c₃':=right_ne_zero_of_mul (right_ne_zero_of_mul cle)
  have pos:0≤(r:ℝ):=r.coe_nonneg
  let cut:=closedBall (0:ℂ) (2*r)
  have sub:closedBall (0:ℂ) (r:ℝ)⊆cut:=closedBall_subset_closedBall (by linarith)
  have zero:(0:ℂ)∈cut:=mem_closedBall_self (by linarith : 0≤2*(r:ℝ))
  have ch(i):AnalyticOnNhd ℂ (valF B z (C₀ i) p) cut:=fun s hs=>hol_of_good B z _ p D (hol s hs) ((good s hs).2.1 i)
  let u:=multi B z off v (∑j:Fin (N+1),j.val) p
  have uh:AnalyticOnNhd ℂ u cut:=by
    intro s hs
    have poly(F:R[X]):AnalyticAt ℂ (p.poly F) s:=by
      induction F using Polynomial.induction_on' with
      | add l r a b=>rw [show p.poly (l+r)=p.poly l+p.poly r by funext w;exact Polynomial.eval₂_add _ _];exact a.add b
      | monomial n c=>rw [show p.poly (monomial n c)=(fun w=>p.η w c*p.clock^n) by funext w;exact Polynomial.eval₂_monomial ..];exact (hol s hs c).mul analyticAt_const
    exact ((hol s hs _).cexp).mul (((poly _).div (poly _) (norm_ne_zero_iff.mp (ne_of_gt ((exp_pos _).trans_le (good s hs).2.2.2)))).pow _)
  have widen(c:ℝ)(le:c≤c₇):exp (c*D)≤exp (c₇*D):=exp_le_exp.mpr (mul_le_mul_of_nonneg_right le hd.le)
  apply cb _ u _ r rr (fun i=>(ch i).mono sub) (uh.mono sub) (fun s hs=>hol_of_good B z P p D (hol s (sub hs)) (good s (sub hs)).1)
    (wr p c₁' fr) _ _ _ _ _
  · intro i;rw [center p c₂' gz i,norm_mul]
    calc _≤exp (c₂*D)*exp (-(Q+c₂)*D):=mul_le_mul (b₂ p 0 (size 0 zero) i (rg i)) small (norm_nonneg _) (exp_pos _).le
         _=_:=by rw [←exp_add];congr 1;ring
  · intro s hs i j
    apply (b₅ _ r rr (ch i) (fun w hw=>b₁ p w (size w hw) i ((good w hw).2.1 i)) j.succ s (sphere_subset_closedBall hs)).trans
    exact widen c₅ (by dsimp [c₇];linarith)
  · intro s hs;let h':=sub (sphere_subset_closedBall hs)
    exact (b₄ p s (good s h').2.2.1 (good s h').2.2.2 (size s h')).trans (widen _ (by dsimp [c₇];linarith))
  · intro s hs;let h':=sub (sphere_subset_closedBall hs)
    exact (b₃ p s (good s h').1 (size s h')).trans (widen _ (by dsimp [c₇];linarith))
  · obtain ⟨j,high⟩:=b₆ p c₃' fr gsafe marksafe (size 0 zero)
    refine ⟨j,le_trans ?_ high.le⟩;apply exp_le_exp.mpr;dsimp [c₇];nlinarith
end EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
end
