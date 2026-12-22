module
public import StrictSectorOrders16
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
variable {k:ℕ}
theorem nodup_simple (P:Polynomial ℂ) (reg:∀y,P.eval y=0→P.derivative.eval y≠0):
    P.roots.Nodup:=by
  apply Multiset.nodup_iff_count_le_one.mpr
  intro y;rw [count_roots];by_contra! lt
  have a:=isRoot_iterate_derivative_of_lt_rootMultiplicity (n:=0) (show 0<P.rootMultiplicity y by omega)
  have b:=isRoot_iterate_derivative_of_lt_rootMultiplicity (n:=1) lt
  exact reg y (by simpa using a) (by simpa using b)

theorem all_roots_numbered (P:Polynomial ℂ) (mon:P.Monic) (reg:∀y,P.eval y=0→P.derivative.eval y≠0):
    ∃f:Fin P.natDegree→ℂ,Function.Injective f ∧ ∀j,P.eval (f j)=0:=by
  let S:=P.roots.toFinset
  have card:Fintype.card S=P.natDegree:=by rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_simple P reg),IsAlgClosed.card_roots_eq_natDegree]
  let e:=((Fintype.equivFinOfCardEq card).symm)
  refine ⟨fun i=>(e i).val,Subtype.val_injective.comp e.injective,fun i=>?_⟩
  exact (mem_roots mon.ne_zero).mp (Multiset.mem_toFinset.mp (e i).property)

theorem eval_numbered (P:Polynomial ℂ) (mon:P.Monic) (f:Fin k→ℂ) (inj:Function.Injective f)
    (deg:P.natDegree=k) (zero:∀j,P.eval (f j)=0) (y:ℂ):P.eval y=∏j,(y-f j):=by
  let S:Finset ℂ:=Finset.univ.map ⟨f,inj⟩
  have le:S.val≤P.roots:=(Multiset.le_iff_subset S.nodup).mpr (by
    intro a ha;obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp (show a∈S from ha)
    exact (mem_roots mon.ne_zero).mpr (zero i))
  have eq:S.val=P.roots:=Multiset.eq_of_le_of_card_le le (by
    rw [IsAlgClosed.card_roots_eq_natDegree,deg];change k≤S.card;simp [S])
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots_of_monic mon,←eq]
  change ∏j∈S,(y-j)=_
  simp [S]

end EAC.ResultI.Toric16.Kummer
end
