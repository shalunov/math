module
public import OrdinaryTorusReadout16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14 Ordinary16 Toric16.General16
variable {d n:ℕ} {P:Fin d→BP n} {S:Set (Vec n)}
theorem simple_root_bank (q:ℂ[X]) (mq:q.Monic) (simple:∀z,q.eval z=0→q.derivative.eval z≠0):
    ∃z:Fin q.natDegree→ℂ,Function.Injective z ∧ (∀t,q.eval t=0↔t∈range z) ∧ q=bankPoly z:=by
  classical
  let J:=q.roots.toFinset
  have card:Fintype.card (↥J)=q.natDegree:=by simpa only [Fintype.card_coe] using simple_roots_card mq.ne_zero simple
  let e:Fin q.natDegree≃↥J:=(Fintype.equivFinOfCardEq card).symm
  let z:=fun i=>(e i).val
  have nd:q.roots.Nodup:=Multiset.nodup_iff_count_le_one.mpr (fun t=>by
    rw [count_roots];by_contra! h
    exact simple t ((one_lt_rootMultiplicity_iff_isRoot mq.ne_zero).mp h).1 ((one_lt_rootMultiplicity_iff_isRoot mq.ne_zero).mp h).2)
  refine ⟨z,Subtype.val_injective.comp e.injective,?_,?_⟩
  · intro t;constructor
    · intro eq
      let j:↥J:=⟨t,Multiset.mem_toFinset.mpr ((mem_roots mq.ne_zero).mpr eq)⟩
      exact ⟨e.symm j,congrArg Subtype.val (e.apply_symm_apply j)⟩
    rintro ⟨i,rfl⟩;exact (mem_roots mq.ne_zero).mp (Multiset.mem_toFinset.mp (e i).2)
  have b:bankPoly z=∏j:↥J,(X-C j.val):=e.prod_comp (fun j=>(X-C j.val:ℂ[X]))
  rw [b,Finset.prod_coe_sort J (fun x:ℂ=>(X-C x:ℂ[X]))];change q=(J.val.map (X-C ·)).prod
  rw [show J.val=q.roots from (Multiset.toFinset_val _).trans nd.dedup]
  exact (IsAlgClosed.splits q).eq_prod_roots_of_monic mq

def numerator (h:Weighted15.RootChart S P) (a:Fin n→ℕ):Polynomial (BP d):=∏i,(h.num i)^(a i)
def denominator (h:Weighted15.RootChart S P) (a:Fin n→ℕ):Polynomial (BP d):=C (∏i,(h.den i)^(a i))
def observed (a:Fin n→ℕ) (y:Vec n):ℂ:=∏i,y i^(a i)
def observant (h:Weighted15.RootChart S P) (a:Fin n→ℕ):Polynomial (BP d):=
  markNorm h.m.natDegree h.m (numerator h a) (denominator h a)
def markedPoint (h:Weighted15.RootChart S P) (v:Vec d) (t:ℂ):Vec n:=
    fun i=>Normal14.height (h.num i) (v,t)/MvPolynomial.eval v (h.den i)
theorem mark_ratio (h:Weighted15.RootChart S P) (a:Fin n→ℕ) (v:Vec d) (t:ℂ):
    ((spec (numerator h a) v).eval t)/((spec (denominator h a) v).eval t)=observed a (markedPoint h v t):=by
  let E:=eval₂RingHom (MvPolynomial.eval v) t
  have co (f:Polynomial (BP d)):E f=Normal14.height f (v,t):=(Polynomial.eval_map ..).symm
  have dco (b:BP d):E (C b)=MvPolynomial.eval v b:=by change eval₂ _ _ _=_;rw [eval₂_C]
  change Normal14.height (numerator h a) (v,t)/Normal14.height (denominator h a) (v,t)=_
  simp only [←co,numerator,denominator,map_prod,map_pow,dco,observed,markedPoint,div_pow,Finset.prod_div_distrib]

/-- The SAME enumeration of the actual affine fibre works simultaneously for
every scalar monomial test. Distinct sheets with the same readout occur
repeatedly on the right. -/
theorem observed_fibre (h:Weighted15.RootChart S P) (v:Vec d) (good:MvPolynomial.eval v h.D≠0):
    ∃Y:Fin h.m.natDegree→Vec n,Function.Injective Y ∧ range Y=S∩(fun x i=>MvPolynomial.eval x (P i)) ⁻¹' {v} ∧
    ∀a:Fin n→ℕ,∃lead:ℂ,lead≠0 ∧ spec (observant h a) v=C lead*bankPoly (fun i=>observed a (Y i)):=by
  let q:=spec h.m v
  have deg:q.natDegree=h.m.natDegree:=h.mon.natDegree_map _
  have bank:∃z:Fin h.m.natDegree→ℂ,Function.Injective z ∧ (∀t,q.eval t=0↔t∈range z) ∧ q=bankPoly z:=by
    rw [←deg];exact simple_root_bank q (h.mon.map _) fun t rt=>(h.full v good t rt).1
  obtain ⟨z,zi,all,eq⟩:=bank
  let Y:=fun i=>markedPoint h v (z i)
  have actual (i):Y i∈S ∧ (fun j=>MvPolynomial.eval (Y i) (P j))=v ∧ MvPolynomial.eval (Y i) h.primitive=z i:=(h.full v good _ ((all _).mpr ⟨i,rfl⟩)).2
  refine ⟨Y,fun i j same=>zi ((actual i).2.2.symm.trans ((congrArg (fun u=>MvPolynomial.eval u h.primitive) same).trans (actual j).2.2)),?_,?_⟩
  · ext y;constructor
    · rintro ⟨i,rfl⟩;exact ⟨(actual i).1,(actual i).2.1⟩
    rintro ⟨ys,(base:(fun i=>MvPolynomial.eval y (P i))=v)⟩
    have back:=h.back y ys;dsimp only at back;rw [base] at back
    obtain ⟨root,coords⟩:=back good
    obtain ⟨i,ei⟩:=(all _).mp root
    exact ⟨i,funext fun j=>by rw [show Y i j=markedPoint h v (z i) j from rfl,ei];exact (coords j).symm⟩
  intro a
  have live (i:Fin h.m.natDegree):((spec (denominator h a) v).eval (z i))≠0:=by
    change (Polynomial.map _ (C _)).eval _ ≠0
    rw [Polynomial.map_C,eval_C,map_prod];simp only [map_pow]
    exact Finset.prod_ne_zero_iff.mpr fun j _=>pow_ne_zero _ (h.denominators v good j)
  have mk:=markNorm_factor (MvPolynomial.eval v) h.m (numerator h a) (denominator h a) z 1
      (by rw [C_1,one_mul];exact eq) live
  simp only [one_pow,one_mul] at mk
  refine ⟨∏i,(spec (denominator h a) v).eval (z i),Finset.prod_ne_zero_iff.mpr (fun j _=>live j),?_⟩
  apply mk.trans
  apply congrArg (_ * ·)
  apply congrArg bankPoly
  exact funext fun j=>mark_ratio h a v (z j)
end EAC.ResultI.StrictCone.Newton16
end
