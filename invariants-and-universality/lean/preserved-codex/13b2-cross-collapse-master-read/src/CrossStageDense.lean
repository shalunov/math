import CrossSupply
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

namespace Stage
variable (s : Stage M P L T D Q R a) (g : Generic (internalOrder s.it.orderOn) G)
    (A : Stock (s.world g)) (tab : DyadicTables T D a s.site (s.before g) A)

include s g tab
theorem find_slot (h : p ∈ segment M G R) {U : (s.world g).obj}
    (B : Presentation (tripleOrder A)) (d : DenseOn (s.world g) B.carrier B.edges U) :
    ∃ v, permitted M T a (segment M G Q) v ∧ (s.world g).mem ((s.before g).name v) U ∧
      ∀ t, M.atPair p a t → linked M D a (segment M G Q) v t := by
  by_cases exist : ∃ t, M.atPair p a t
  · obtain ⟨t,ht⟩ := exist
    have ht' := s.slot g h ht
    obtain ⟨y,hy,j⟩ := d.2 _ ((B.valid _).mpr (tab.names _ ht'))
    obtain ⟨v,hv,rfl⟩ := tab.full _ ((B.valid _).mp (d.1 _ hy))
    refine ⟨v,hv,hy,?_⟩
    intro u hu
    have e := ((s.it.conditions _).mp ((s.right _).mp h.2).1).1.2.1 _ _ _ ht hu
    subst u
    exact (tab.compares _ _ hv ht').mp ((B.edge _ _).mp j).2.2
  have ne : ∃ x, Triple A x := by
    obtain ⟨f,v,_⟩ := weakest (s.world g)
    exact ⟨_,(triple_iff A _ _ _).mpr ⟨v,empty_stock A,fun _ e =>
      ((s.world g).laws.empty_spec _ e).elim⟩⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,_⟩ := d.2 _ ((B.valid _).mpr hx)
  obtain ⟨v,hv,rfl⟩ := tab.full _ ((B.valid _).mp (d.1 _ hy))
  exact ⟨_,hv,hy,fun t ht => (exist ⟨_,ht⟩).elim⟩

end Stage

end IU13B2.Dyadic.Cross
