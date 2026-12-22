module
public import OrdinaryCommonCatalogue16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14 Ordinary16 Toric16.General16
variable {n d e:ℕ} {W:Set (Point n)}
theorem Catalogue.balance {L:Layout W d}(C:Catalogue L)(m:Model W e)(ih:Fin d)(o:WeightCone d)(r:Fin d→ℕ)
    (mv:mobile o (direction r))(tr:SimpleAlong C.walls o (direction r))(p:WeightCone n):
    vectorFlux L.jets (C.mass (side C.walls o (direction r))) o (direction r) p =
    vectorFlux L.jets (C.mass (side C.walls o (-(direction r)))) o (direction r) p :=by
  apply vector_balance m L ih o r mv _ _ (C.side_stable o _ tr) _ p
  apply C.side_stable;intro f hf hz;simpa using tr f hf hz

theorem wall_separating_sample (J:Finset (Branch d n)) (f:Cut d) (u:WeightCone d) (tr:f u≠0)
    {G:Set f.ker} (op:IsOpen G)(ne:G.Nonempty):
    ∃o:f.ker,o∈G ∧ mobile o.val u ∧ ∀i∈J,∀j∈J,
      i o.val=j o.val ↔ ∀z∈f.ker,i z=j z:=by
  let p:=fun a:↥J×↥J=>(a.1.val-a.2.val).comp f.ker.subtype
  let N:={a:↥J×↥J//p a≠0}
  have den (a:N):Dense (((p a.val).ker:Set f.ker)ᶜ):=by
    rw [← interior_eq_empty_iff_dense_compl];apply not_nonempty_iff_eq_empty.mp
    exact fun h=>a.2 (LinearMap.ker_eq_top.mp ((p a.val).ker.eq_top_of_nonempty_interior' h))
  have ops (a:N):IsOpen (((p a.val).ker:Set f.ker)ᶜ):=(p a.val).ker.closed_of_finiteDimensional.isOpen_compl
  let D:=⋂a:N,(((p a.val).ker:Set f.ker)ᶜ)
  have dense:Dense D:=dense_iInter_of_isOpen ops den
  obtain ⟨o,⟨go,avoid⟩,mv⟩:=wall_sample f u tr (op.inter (isOpen_iInter_of_finite ops)) (dense.inter_open_nonempty G op ne)
  refine ⟨o,go,mv,?_⟩;intro i hi j hj
  let a:↥J×↥J:=(⟨i,hi⟩,⟨j,hj⟩)
  constructor
  · intro eq z hz
    have zero:p a=0:=by
      by_contra bad
      exact mem_iInter.mp avoid ⟨a,bad⟩ (show p a o=0 by simpa [p,a] using sub_eq_zero.mpr eq)
    have k:=LinearMap.congr_fun zero ⟨z,hz⟩
    simpa [p,a,sub_eq_zero] using k
  exact fun h=>h _ o.2
end EAC.ResultI.StrictCone.Newton16
end
