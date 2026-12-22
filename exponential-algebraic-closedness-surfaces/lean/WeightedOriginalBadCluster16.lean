module
public import WeightedDeepCluster16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 100000
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix Metric Real MeromorphicOn
open scoped Classical NNReal ENNReal
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b k:ℕ}
namespace OldArc
def Charged (x y:Fin k→R)(B:DifferentialLeaf R)(z:Fin b→R)(W:R[X])(P G H:LaurentRing (T B.L) b)(N:ℕ):Prop:=
  ∃C₀ R₀:Fin N→LaurentRing (T B.L) b,∃v:T B.L,
    ∃cut guard:R[X],cut≠0 ∧guard≠0 ∧∃m:ℕ,∃marks:Fin m→R[X]×R[X],∀H₀:ℝ,0≤H₀→
    ∃a>0,∃Q>0,∀ᶠD:ℝ in atTop,∀(p:OldArc x y)(r:ℝ≥0),exp (-D)≤(r:ℝ)→
      p.readC cut≠0→Mero.D (p.readM W)=1→exp (-D)≤‖p.readC guard‖→
      (∀i,‖p.readC (marks i).1‖≤exp D ∧ ‖p.readC (marks i).2‖≤exp D)→
      (∀s∈closedBall (0:ℂ) (2*r),∀i,‖p.η s (z i)‖≤H₀*D)→
      (∀s∈closedBall (0:ℂ) (2*r),∀c:R,AnalyticAt ℂ (fun w=>p.η w c) s)→
      (∀s∈closedBall (0:ℂ) (2*r),GoodAt B P p s D ∧ (∀i,GoodAt B (C₀ i) p s D) ∧
        ‖p.poly (displayTime B v).num s‖≤exp D ∧ exp (-D)≤‖p.poly (displayTime B v).den s‖)→
      (∀i,GoodAt B (R₀ i) p 0 D)→valF B z G p 0=0→‖valF B z H p 0‖≤exp (-Q*D)→
      ∃e∈Icc a (a+1),(N:ℤ)≤∑ᶠs,divisor (valF B z P p) (closedBall 0 (exp (-e*D))) s
end OldArc
variable {n:ℕ}{K:Type}[Field K][Algebra ℂ K]{V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem original_bad_cluster (hq:Generic V q)(sf:Surface V)(st:Strict V)(A:Rows k n)(ai:Indep A)(sat:Sat A)
    (kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    (U:Rows (k+b) n)(rank:Indep U)(left:∀j,U (Fin.castAdd b j)=A j)
    {J:Type}[Countable J](cut:J→OldRing q A)(cn:∀i,cut i≠0):
    let z:=fun j:Fin b=>rowSlot q A (U (Fin.natAdd k j))
    ∃B:DifferentialLeaf (OldRing q A),(∀i,B.η 0 (cut i)≠0) ∧
    ∀G H:LaurentRing (T B.L) b,Irreducible G→¬G∣H→∃C m₀:ℕ,∀M≥m₀,
    ∃N:ℕ,0<N ∧∃P:LaurentRing (T B.L) b,P≠0 ∧
    (∀a∈P.coeff.support,(∀j,a j≤0) ∧ (∑j,|a j|)*(M+1:ℕ)≤C*N) ∧
    ∀W:(OldRing q A)[X],OldArc.Charged (addRead q A) (mulRead q A) B z W P G H N:=by
  classical
  intro z
  obtain ⟨B,clean,u,full,unit,logs,bank⟩:=framed_physical_bank hq sf st A ai sat kp kn lo hi U rank left cut cn
  letI:=timeAlgebra (Algebra.ofId ℂ B.L)
  letI:=timeAlgebra (Algebra.ofId ℂ Mero.M)
  letI:=timeAlgebra (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  letI:IsScalarTower (T ℂ) (T B.L) (T Mero.M):=time_tower (IsScalarTower.toAlgHom ℂ B.L Mero.M)
  obtain ⟨δ,D,φ,inj,mon,rd,rf,co,ct,_,bb⟩:=bank
  refine ⟨B,clean,?_⟩;intro G H gi nd
  obtain ⟨C,m₀,bk⟩:=bb G H gi nd
  refine ⟨C,m₀,?_⟩;intro M md
  obtain ⟨q₁,wid,_⟩:=bk M md
  refine ⟨q₁.k.h*q₁.e.l,q₁.positive,q₁.residual,q₁.residual_ne,wid,?_⟩
  intro W
  let F(i):=algebraMap (T B.L) (LaurentRing (T B.L) b) (q₁.e.β (q₁.ix i).2)*q₁.k.H (q₁.ix i).1
  let R'(i):=algebraMap (T B.L) (LaurentRing (T B.L) b) (q₁.e.β (q₁.ix i).2)*q₁.k.B (q₁.ix i).1
  let v:=δ (embedTime B W)
  obtain ⟨cc,cn,wr⟩:=OldArc.original_read_identity B z u full unit logs δ D φ inj mon rd rf co q₁ W
  obtain ⟨ck,kn,cp⟩:=OldArc.pair_center_cut (F:=T ℂ) (x:=addRead q A) (y:=mulRead q A) B z q₁.k _
    (fun i=>q₁.e.β (q₁.ix i).2) (fun i=>(q₁.ix i).1)
  obtain ⟨j,jp,I,mat⟩:=true_jet_matrix B z δ D φ inj mon rd rf co ct q₁.residual q₁.residual_ne
  have hj:=OldArc.prior_jet _ _ B u full unit logs δ rd W z q₁.residual jp I mat
  have charge {L:ℕ}(F' R'':Fin L→LaurentRing (T B.L) b)(pos:0<L)
    (eq:∀p:OldArc (addRead q A) (mulRead q A),p.readC cc≠0→Mero.D (p.readM W)=1→
      OldArc.valF B z q₁.residual p=ᶠ[𝓝[≠] (0:ℂ)] (fun s=>OldArc.multi B z q₁.offset v (∑j:Fin L,j.val) p s*actual (fun i=>OldArc.valF B z (F' i) p) s))
    (ce:∀p:OldArc (addRead q A) (mulRead q A),p.readC ck≠0→OldArc.valF B z G p 0=0→
      ∀i,OldArc.valF B z (F' i) p 0=OldArc.valF B z (R'' i) p 0*OldArc.valF B z H p 0):
      OldArc.Charged (addRead q A) (mulRead q A) B z W q₁.residual G H L:=by
    cases L with
    | zero=>omega
    | succ l=>exact ⟨F',R'',v,OldArc.deep_cluster B z W q₁.residual G H q₁.offset v F' R'' hj cc ck cn kn eq ce⟩
  apply charge F R' q₁.positive _ cp
  intro p g free
  exact OldArc.analytic_wronskian_near B z q₁.residual q₁.offset v F p (wr p g free)
end EAC.ResultI.Weighted15.Leaf16.Spread
end
