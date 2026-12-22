module
public import WeightedOriginalBadCluster16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
open Filter Metric Set Topology Polynomial Algebra AddMonoidAlgebra Matrix Real MeromorphicOn
open scoped Classical NNReal
namespace EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b k:ℕ}{x y:Fin k→R}
def numerators (B:DifferentialLeaf R)(g:LaurentRing (T B.L) b):Finset R[X]:=g.coeff.support.image (fun i=>(displayTime B (g.coeff i)).num)
def denominators (B:DifferentialLeaf R)(g:LaurentRing (T B.L) b):Finset R[X]:=g.coeff.support.image (fun i=>(displayTime B (g.coeff i)).den)
theorem den_ok (B:DifferentialLeaf R)(g:LaurentRing (T B.L) b):0∉denominators B g:=by
  rintro h;obtain ⟨i,_,e⟩:=Finset.mem_image.mp h;exact (displayTime B _).den_ne e
theorem prior_of_marks {B:DifferentialLeaf R}{g:LaurentRing (T B.L) b}{p:OldArc x y}{s:ℂ}{D:ℝ}
    (u:∀h∈numerators B g,‖p.poly h s‖≤exp D)(l:∀h∈denominators B g,exp (-D)≤‖p.poly h s‖):GoodAt B g p s D:=
  fun i hi=>⟨u _ (Finset.mem_image_of_mem _ hi),l _ (Finset.mem_image_of_mem _ hi)⟩
def markGood (up lo:Finset R[X])(p:OldArc x y)(s:ℂ)(D:ℝ):Prop:=
  (∀h∈up,‖p.poly h s‖≤exp D) ∧∀h∈lo,exp (-D)≤‖p.poly h s‖
theorem finite_prior_charge (B:DifferentialLeaf R)(z:Fin b→R)(W:R[X])(P G H:LaurentRing (T B.L) b)(N:ℕ)
    (charge:Charged x y B z W P G H N):
    ∃up lo:Finset R[X],0∉lo ∧∀H₀:ℝ,0≤H₀→∃a>0,∃Q>0,∀ᶠD:ℝ in atTop,∀(p:OldArc x y)(r:ℝ≥0),
      exp (-D)≤(r:ℝ)→Mero.D (p.readM W)=1→(∀s∈closedBall (0:ℂ) (2*r),markGood up lo p s D ∧
      (∀i,‖p.η s (z i)‖≤H₀*D) ∧ (∀c:R,AnalyticAt ℂ (fun w=>p.η w c) s))→
      valF B z G p 0=0→‖valF B z H p 0‖≤exp (-Q*D)→
      ∃e∈Icc a (a+1),(N:ℤ)≤∑ᶠs,divisor (valF B z P p) (closedBall 0 (exp (-e*D))) s:=by
  classical
  obtain ⟨C,F,v,cut,guard,cn,gn,m,M,prop⟩:=charge
  let forms:Finset (LaurentRing (T B.L) b):=insert P ((Finset.univ.image C) ∪ (Finset.univ.image F))
  let up:Finset R[X]:=insert (displayTime B v).num ((forms.biUnion (numerators B))∪(Finset.univ.image fun i=>(M i).1)∪(Finset.univ.image fun i=>(M i).2))
  let lo:Finset R[X]:=insert cut (insert guard (insert (displayTime B v).den (forms.biUnion (denominators B))))
  have zero:0∉lo:=by
    simp only [lo,Finset.mem_insert,Finset.mem_biUnion];rintro (e|e|e|⟨g,_,e⟩)
    · exact cn e.symm
    · exact gn e.symm
    · exact (displayTime B v).den_ne e.symm
    · exact den_ok B g e
  refine ⟨up,lo,zero,?_⟩;intro H₀ hp;obtain ⟨a,ap,Q,qp,ev⟩:=prop H₀ hp
  refine ⟨a,ap,Q,qp,ev.mono ?_⟩;intro D hd p r rad sp loc
  have z0:(0:ℂ)∈closedBall (0:ℂ) (2*r):=mem_closedBall_self (by positivity)
  have l0:=(loc 0 z0).1
  have lg(s)(hs:s∈closedBall (0:ℂ) (2*r))(g)(hg:g∈forms):GoodAt B g p s D:=by
    apply prior_of_marks
    · intro h hi;apply (loc s hs).1.1;have bh:=Finset.mem_biUnion.mpr ⟨g,hg,hi⟩;simp [up,bh]
    · intro h hi;apply (loc s hs).1.2;have bh:=Finset.mem_biUnion.mpr ⟨g,hg,hi⟩;simp [lo,bh]
  apply hd p r rad
  · exact norm_ne_zero_iff.mp ((exp_pos _).trans_le (l0.2 cut (by simp [lo]))).ne'
  · exact sp
  · exact l0.2 guard (by simp [lo])
  · intro i;exact ⟨l0.1 _ (by simp [up]),l0.1 _ (by simp [up])⟩
  · exact fun s hs=>(loc s hs).2.1
  · exact fun s hs=>(loc s hs).2.2
  · intro s hs;refine ⟨lg s hs _ (by simp [forms]),fun i=>lg s hs _ (by simp [forms]),(loc s hs).1.1 _ (by simp [up]),(loc s hs).1.2 _ (by simp [lo])⟩
  · exact fun i=>lg 0 z0 _ (by simp [forms])
end EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
end
