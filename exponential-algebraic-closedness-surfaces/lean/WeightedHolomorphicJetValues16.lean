module
public import WeightedPhysicalRows16
public import WeightedZeroedWronskian16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b:ℕ}
/-- True evaluations of holomorphic meromorphic germs at the center.
A pole receives no value; an analytic representative is required. -/
def HasAt (a:Mero.M)(c:ℂ):Prop:=∃f:ℂ→ℂ,AnalyticAt ℂ f 0 ∧ a.val=Mero.raw f ∧ f 0=c
namespace HasAt
theorem unique {a:Mero.M}{u v:ℂ}(h:HasAt a u)(g:HasAt a v):u=v:=by
  obtain ⟨f,hf,fa,rfl⟩:=h;obtain ⟨g,hg,ga,rfl⟩:=g
  exact ((hf.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hg.continuousAt).mp (Mero.eq_germ.mp (fa.symm.trans ga))).self_of_nhds
theorem zero:HasAt 0 0:=⟨fun _=>0,analyticAt_const,rfl,rfl⟩
theorem add {a b:Mero.M}{u v:ℂ}(ha:HasAt a u)(hb:HasAt b v):HasAt (a+b) (u+v):=by
  obtain ⟨f,hf,fa,rfl⟩:=ha;obtain ⟨g,hg,gb,rfl⟩:=hb
  refine ⟨f+g,hf.add hg,?_,rfl⟩;change a.val+b.val=_;rw [fa,gb];rfl
theorem mul {a b:Mero.M}{u v:ℂ}(ha:HasAt a u)(hb:HasAt b v):HasAt (a*b) (u*v):=by
  obtain ⟨f,hf,fa,rfl⟩:=ha;obtain ⟨g,hg,gb,rfl⟩:=hb
  refine ⟨f*g,hf.mul hg,?_,rfl⟩;change a.val*b.val=_;rw [fa,gb];rfl
theorem sum {J:Type}(s:Finset J)(a:J→Mero.M)(c:J→ℂ)(h:∀i∈s,HasAt (a i) (c i)):
    HasAt (∑i∈s,a i) (∑i∈s,c i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa only [Finset.sum_empty] using zero
  | @insert i s hn ih=>simp only [Finset.sum_insert hn];exact add (h i (Finset.mem_insert_self ..)) (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))
theorem jets {a:Mero.M}{f:ℂ→ℂ}(hf:AnalyticAt ℂ f 0)(af:a.val=Mero.raw f)(j:ℕ):
    HasAt (Mero.D^[j] a) (iteratedDeriv j f 0):=by
  refine ⟨_,derivatives hf j,?_,rfl⟩
  induction j with
  | zero=>simpa using af
  | succ j ih=>rw [Function.iterate_succ_apply',iteratedDeriv_succ];exact congrArg Mero.draw ih
end HasAt
namespace OldArc
variable {k:ℕ}{x y:Fin k→R}(p:OldArc x y)
theorem scalar_at {E:Type}[Field E]{g:R[X]→+*E}{v:E}(q:Display g v)(nz:p.readC q.den≠0):
    HasAt (q.read p.readM) (q.read p.readC):=⟨_,p.scalar_hol q nz,p.scalar_read q,rfl⟩
theorem val_hol (B:DifferentialLeaf R)(P:LaurentRing (T B.L) b){N:ℕ}(J:Fin N≃↥P.coeff.support)(z:Fin b→R)
    (ok:∀j,p.readC (displayTime B (P.coeff (J j).val)).den≠0):AnalyticAt ℂ (value B P J z p) 0:=by
  unfold value;exact Finset.analyticAt_fun_sum _ (fun j _=>(p.scalar_hol _ (ok j)).mul ((p.hol _).cexp))
end OldArc
end EAC.ResultI.Weighted15.Leaf16.Spread
end
