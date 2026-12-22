module
public import WeightedGraphCover16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
variable {A X E:Type*}[TopologicalSpace A][TopologicalSpace X][TopologicalSpace E]
variable [SimplyConnectedSpace A][LocallyPathConnectedSpace A]
def LiftBank (p:E→X)(f:C(A,X)):= {g:C(A,E) // p ∘ g=f}
def liftEval {p:E→X}{f:C(A,X)}(a:A)(g:LiftBank p f):{e:E // p e=f a}:=
  ⟨g.val a,congrFun g.2 a⟩
/-- Every fibre is enumerated by precisely the same analytic-continuation
indices, on the simply connected logarithmic parameter domain. -/
def evalEquiv {p:E→X}(cover:IsCoveringMap p)(f:C(A,X))(a:A):
    LiftBank p f ≃ {e:E // p e=f a}:=by
  apply Equiv.ofBijective (liftEval a)
  constructor
  · intro g h eq
    have eqv:g.val a=h.val a:=congrArg Subtype.val eq
    obtain ⟨k,hk,uniq⟩:=cover.existsUnique_continuousMap_lifts f a (h.val a) (congrFun h.2 a)
    apply Subtype.ext;exact (uniq _ ⟨eqv,g.2⟩).trans (uniq _ ⟨rfl,h.2⟩).symm
  · rintro ⟨e,he⟩
    obtain ⟨g,⟨ha,en⟩,_⟩:=cover.existsUnique_continuousMap_lifts f a e he
    exact ⟨⟨g,en⟩,Subtype.ext ha⟩
def deckPull {p:E→X}{f:C(A,X)}(d:A≃ₜA)(iso:∀a,f (d a)=f a):
    Equiv.Perm (LiftBank p f) where
  toFun g:=⟨g.val.comp ⟨d,d.continuous⟩,funext fun a=>(congrFun g.2 (d a)).trans (iso a)⟩
  invFun g:=⟨g.val.comp ⟨d.symm,d.symm.continuous⟩,funext fun a=>(congrFun g.2 (d.symm a)).trans (by simpa using (iso (d.symm a)).symm)⟩
  left_inv g:=by apply Subtype.ext;ext a;change g.val (d (d.symm a))=g.val a;rw [d.apply_symm_apply]
  right_inv g:=by apply Subtype.ext;ext a;change g.val (d.symm (d a))=g.val a;rw [d.symm_apply_apply]
theorem deckPull_pow {p:E→X}{f:C(A,X)}(d:A≃ₜA)(iso:∀a,f (d a)=f a)(g:LiftBank p f)(m:ℕ)(a:A):
    (((deckPull d iso)^m) g).val a=g.val (d^[m] a):=by
  induction m generalizing a with
  | zero=>rfl
  | succ n ih=>
    rw [pow_succ',Equiv.Perm.mul_apply]
    change (((deckPull d iso)^n) g).val (d a)=g.val (d^[n+1] a)
    rw [ih,Function.iterate_succ_apply]
/-- A finite covering's lifted branches are periodic under a finite power
of any deck translation of the parameter; no labeling hypothesis. -/
theorem finite_monodromy {p:E→X}(cover:IsCoveringMap p)(f:C(A,X))(a:A)
    [Finite {e:E // p e=f a}](d:A≃ₜA)(iso:∀a,f (d a)=f a):
    ∃m:ℕ,0<m ∧ ∀g:LiftBank p f,∀x:A,g.val (d^[m] x)=g.val x:=by
  letI : Finite (LiftBank p f):=Finite.of_equiv _ (evalEquiv cover f a).symm
  let σ:=deckPull (p:=p) d iso
  refine ⟨orderOf σ,orderOf_pos σ,fun g x=>?_⟩
  rw [←deckPull_pow d iso,show (deckPull (p:=p) d iso)^orderOf σ=1 from pow_orderOf_eq_one σ]
  rfl
end EAC.ResultI.Weighted15.Divisor16
end
