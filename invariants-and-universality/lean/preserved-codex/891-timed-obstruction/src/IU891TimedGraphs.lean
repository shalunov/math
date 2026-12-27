import IU891TimedResponse
import IU892MGraphs

/-! Exact pair, lookup and graph conversions for small tests. -/
open IU823FO IU881 Classical
open IU.SmallTests (OP Get MapTo PowerOf ProductOf AgreeBefore SameAt FirstStrategy SecondStrategy)
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4800
variable {M : Model.{u}}

variable {a b r x y z f p : M.obj} {u v : Fn M}

theorem ordered (x y : M.obj) : OP (M.ordered x y) x y :=
  ⟨M.pair x x,M.pair x y,fun z => (M.pair_spec x x z).trans (iff_of_eq (or_self _)),
    M.pair_spec x y,M.pair_spec _ _⟩

theorem op_iff : OP p x y ↔ p = M.ordered x y :=
  ⟨fun h => (zf M).uniqOp h (ordered x y),by rintro rfl; exact ordered _ _⟩

theorem get_iff : Get f x y ↔ M.mem (M.ordered x y) f := by
  constructor
  · rintro ⟨p,h,e⟩
    rw [op_iff.mp h] at e
    exact e
  · exact fun h => ⟨_,ordered _ _,h⟩

theorem get_read (g : IU.SmallTests.Graph f a) (e : Get f x y) :
    read M f x = y := pick_spec (p:=M.atPair f x) (get_iff.mp e)
      (fun _ h => g.2.2 _ _ _ (get_iff.mpr h) e)

theorem read_at (g : IU.SmallTests.Graph f a) (hx : M.mem x a) :
    Get f x (read M f x) := by
  obtain ⟨y,e⟩ := g.2.1 x hx
  rw [get_read g e]
  exact e

theorem map_iff : MapTo f a b ↔ Maps M a b f := by
  constructor
  · intro g
    refine ⟨fun t => ⟨?_,?_⟩,fun i hi => g.range (read_at g.1 hi)⟩
    · intro ht
      obtain ⟨i,j,hi,e⟩ := g.1.1 _ ht
      exact ⟨i,hi,by rw [get_read g.1 (show Get f i j from ⟨_,e,ht⟩)]; exact op_iff.mp e⟩
    · rintro ⟨i,hi,rfl⟩
      exact get_iff.mp (read_at g.1 hi)
  · intro g
    have h {i j} (e : Get f i j) : M.mem i a ∧ j = read M f i := by
      obtain ⟨t,ht,q⟩ := (g.1 _).mp (get_iff.mp e)
      obtain ⟨rfl,k⟩ := op_inj (M:=M) q
      exact ⟨ht,k⟩
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro t ht
      obtain ⟨i,hi,rfl⟩ := (g.1 t).mp ht
      exact ⟨i,_,hi,ordered _ _⟩
    · exact fun i hi => ⟨_,get_iff.mpr ((g.1 _).mpr ⟨i,hi,rfl⟩)⟩
    · exact fun _ _ _ u v => (h u).2.trans (h v).2.symm
    · intro i j e
      rw [(h e).2]
      exact g.2 _ (h e).1

theorem map_graph (g : MapTo f M.omega M.omega) : Graph (val M f) f := by
  have eq (i : N M) : (val M f i).v = read M f i.v :=
    congrArg N.v (asN_v (⟨_,g.range (read_at g.1 i.ok)⟩ : N M))
  intro t
  rw [(map_iff.mp g).1]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,by rw [eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i.v,i.ok,by rw [eq]⟩

theorem graph_map (h : Graph u f) : MapTo f M.omega M.omega := by
  have eq (i : N M) : read M f i.v = (u i).v :=
    pick_spec (p:=M.atPair f i.v) ((h _).mpr ⟨i,rfl⟩) (by
      intro y e
      obtain ⟨j,ej⟩ := (h _).mp e
      obtain ⟨k,l⟩ := op_inj (M:=M) ej
      rw [N.ext k]
      exact l)
  apply map_iff.mpr
  constructor
  · intro t
    rw [h]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.v,i.ok,by rw [eq]⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,by rw [← eq]⟩
  · intro i hi
    rw [eq ⟨i,hi⟩]
    exact (u _).ok

theorem get_graph (h : Graph u x) (i : N M) : Get x i.v (u i).v :=
  get_iff.mpr ((h _).mpr ⟨i,rfl⟩)

theorem same_iff (hx : Graph u x) (hy : Graph v y) (i : N M) :
    SameAt x y i.v ↔ u i = v i := by
  refine ⟨fun h => N.ext (h _ _ (get_graph hx i) (get_graph hy i)),?_⟩
  intro e a b ha hb
  rw [(graph_map hx).single ha (get_graph hx i),(graph_map hy).single hb (get_graph hy i),e]

theorem payoff_typed (hr : PowerOf r M.omega M.omega) (hp : ProductOf p r r)
    (h : IU.SmallTests.Sub a p) (t : M.obj) (ht : M.mem t a) :
    ∃ u v, pairPlay (M:=M) u v t := by
  obtain ⟨x,y,hx,hy,e⟩ := (hp _).mp (h _ ht)
  exact ⟨_,_,x,y,map_graph ((hr x).mp hx),map_graph ((hr y).mp hy),op_iff.mp e⟩

theorem payoff_iff (hx : Graph u x) (hy : Graph v y) :
    (∃ z, pairPlay u v z ∧ M.mem z a) ↔ Get a x y := by
  rw [get_iff]
  constructor
  · rintro ⟨z,⟨f,g,hf,hg,rfl⟩,h⟩
    rwa [hx.eq hf,hy.eq hg]
  · exact fun h => ⟨_,⟨x,y,hx,hy,rfl⟩,h⟩

end IU891.Timed
