import CrossLiftDense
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
theorem active_le (hp : p ∈ segment M G R) (hq : q ∈ segment M G R)
    (l : M.atPair L q p) (b : M.atPair p a t) :
    ∃ v, M.atPair q a v ∧
      IU11121.Forcing.Refines (tripleOrder A) ((s.before g).name v) ((s.before g).name t) := by
  obtain ⟨v,hv,k⟩ := s.reverse_at g hp hq l b
  have u := s.slot g hp b
  have w := s.slot g hq hv
  exact ⟨v,hv,tab.names _ w,tab.names _ u,(tab.compares _ _ w u).mpr k⟩

theorem active_generic : Generic (tripleOrder A) (s.active g A) := by
  obtain ⟨B⟩ := triple_presentation A
  have meets := fun U d => s.active_meets g A tab B (U := U) d
  apply meets_generic B
  refine ⟨?_,?_,?_,?_,meets⟩
  · rintro _ ⟨_,_,_,_,k⟩
    exact (B.valid _).mpr k.2.1
  · obtain ⟨z,_,h⟩ := meets B.carrier
      ⟨fun _ e => e,fun _ e => ⟨_,e,(graph_order B).refl _ e⟩⟩
    exact ⟨_,h⟩
  · rintro x y ⟨p,hp,t,f,l⟩ _ r
    exact ⟨p,hp,t,f,l.trans ((B.edge _ _).mp r)⟩
  · rintro x y ⟨p,hp,t,f,l⟩ ⟨q,hq,u,j,k⟩
    obtain ⟨r,hr,b,d⟩ := (s.after_meets g).directed _ _ hp hq
    obtain ⟨v,hv,w⟩ := s.active_le g A tab hp hr b f
    obtain ⟨i,hi,z⟩ := s.active_le g A tab hq hr d j
    have eq := ((s.it.conditions _).mp ((s.right _).mp hr.2).1).1.2.1 _ _ _ hv hi
    subst i
    exact ⟨_,s.active_name g A tab hr hv,(B.edge _ _).mpr (w.trans l),(B.edge _ _).mpr (z.trans k)⟩

theorem successor_forward (h : p ∈ segment M G R) (pr : Prefix M p a x) :
    x ∈ segment M G Q ∧ ∀ v, M.atPair p a v → (s.before g).name v ∈ s.active g A :=
  ⟨s.restrict_mem g h pr,fun _ t => s.active_name g A tab h t⟩

end Stage

end IU13B2.Dyadic.Cross
