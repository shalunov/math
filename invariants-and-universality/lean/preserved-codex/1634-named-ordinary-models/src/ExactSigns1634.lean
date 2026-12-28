import MixedDecision1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z w q d e r p f g u J F X I O H : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

include B v s in
theorem exact_signs (k : DirectedIn C.graph I) (h : Below M I omega) :
    ∃ q d e r, GView C q d e r ∧ (∀ t ∈ I, pair (GData q d e r) t ∈ C.graph.orderCode) ∧
      ∀ z ∈ r, ∃ p f g u, GData p f g u ∈ I ∧ z ∈ u := by
  obtain ⟨root,l⟩ := stage_fusion B v C (s.down B v) k h
  obtain ⟨q,d,e,r,eq,m⟩ := graph_view C root.property
  rw [eq] at l
  have u := (v.steps B).2.2.base
  have y := atoms_size B u
  have v' := (v.bc B).2
  obtain ⟨A,n,j,f⟩ := join_field B k h .signs (Ranked.mul B v' (u.rank y.1 y.2))
    (fun _ _ _ _ t => ⟨t.entries.2.1,t.entries.count B v⟩)
  have inc {b c o p} (w : GData b c o p ∈ I) : p ⊆ A :=
    fun _ x => (f _).mpr ⟨_,_,_,_,w,x⟩
  have sa : Support M c b a A := ⟨n.1,j,_,v.first.2.1.1,n.2⟩
  have y : GView C q d e A := by
    refine ⟨m.base,m.dom,m.edges,m.graph,sa,(passes_iff B m.base_mem m.dom m.edges sa).mpr ?_⟩
    intro i im a am z
    obtain ⟨_,_,_,_,k',u⟩ := (f _).mp z
    have t := graph_le C (l _ k')
    refine ⟨((k.view k').durable B (s.down B v) t.1 m.dom m.edges m.graph t.2.1
      sa (inc k') im am u).1,?_⟩
    intro x xm z'
    obtain ⟨_,_,_,_,r',b⟩ := (f _).mp z'
    obtain ⟨_,_,_,_,w,⟨_,_,u'⟩,⟨_,_,b'⟩⟩ := k.joint k' r'
    have t := graph_le C (l _ w)
    exact ((k.view w).durable B (s.down B v) t.1 m.dom m.edges m.graph t.2.1
      sa (inc w) im am (u' u)).2 _ xm (b' b)
  refine ⟨_,_,_,_,y,?_,fun _ t => (f _).mp t⟩
  intro z a
  obtain ⟨_,_,_,_,rfl,t⟩ := graph_view C (k.sub a)
  have o := graph_le C (l _ a)
  exact gdata_order B y t o.1 o.2.1 (inc a)

end IU1634.Internal
