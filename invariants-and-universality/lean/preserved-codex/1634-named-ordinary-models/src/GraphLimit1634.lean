import GraphBase1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {I a b c t O H q d e r : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H}

theorem Graph.edges_sub (h : Graph M b a d e) : e ⊆ prod b b := by
  intro z m
  obtain ⟨_,x,_,y,rfl⟩ := mem_prod.mp (h.2.2.1 m)
  exact pair_mem_prod.mpr ⟨h.1 x,h.1 y⟩

include B in
theorem graph_limit (v : Levels M l a b c t) (u : DirectedIn C.graph I)
    (s : Below M I omega) :
    ∃ D ∈ M, ∃ E ∈ M, Graph M b a D E ∧
      ∀ q d e r, GData q d e r ∈ I → Induces D E d e := by
  have a := (v.steps B).1
  have x := (v.bc B).1
  obtain ⟨D,m,n,h⟩ := join_field B u s .vertices x (fun _ _ _ _ w =>
    ⟨w.graph.1,w.dom,a.reduce B w.dom w.graph.2.1⟩)
  obtain ⟨E,l,_,k⟩ := join_field B u s .edges (Ranked.mul B x x) (by
    intro q d e r t
    have i : AtMost M omega d := ⟨t.dom,a.reduce B t.dom t.graph.2.1⟩
    exact ⟨t.graph.edges_sub,(i.times B i B.omega_square).subset B B.nat t.edges t.graph.2.2.1⟩)
  have inc {q d e r} (w : GData q d e r ∈ I) : d ⊆ D ∧ e ⊆ E :=
    ⟨fun _ t => (h _).mpr ⟨_,_,_,_,w,t⟩,fun _ t => (k _).mpr ⟨_,_,_,_,w,t⟩⟩
  refine ⟨_,m.1,_,l.1,⟨n,⟨_,a.next.1,m.2⟩,?_,?_⟩,?_⟩
  · intro z i
    obtain ⟨_,_,_,_,w,y⟩ := (k _).mp i
    obtain ⟨_,b,_,c,rfl⟩ := mem_prod.mp ((u.view w).graph.2.2.1 y)
    exact pair_mem_prod.mpr ⟨(inc w).1 b,(inc w).1 c⟩
  · intro z j
    obtain ⟨_,_,_,_,w,y⟩ := (h _).mp j
    refine ⟨(inc w).2 (((u.view w).graph.2.2.2 _ y).1),?_⟩
    intro p _ i
    obtain ⟨_,_,_,_,t,b⟩ := (k _).mp i
    have g := (u.view t).graph
    obtain ⟨x,l⟩ := pair_mem_prod.mp (g.2.2.1 b)
    exact (inc t).2 ((g.2.2.2 _ x).2 _ l b)
  intro q d e r i
  refine ⟨(inc i).1,fun z x p y => ⟨?_,fun w => (inc i).2 w⟩⟩
  intro w
  obtain ⟨_,_,_,_,j,o⟩ := (k _).mp w
  obtain ⟨_,_,_,_,_,⟨_,g,_⟩,⟨_,h,_⟩⟩ := u.joint i j
  obtain ⟨b,c⟩ := pair_mem_prod.mp ((u.view j).graph.2.2.1 o)
  exact (g.2 _ x _ y).mp ((h.2 _ b _ c).mpr o)

end IU1634.Internal
