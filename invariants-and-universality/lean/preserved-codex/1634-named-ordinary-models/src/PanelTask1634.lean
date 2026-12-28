import PanelCross1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {T U : GPanel C}

def GridOf (T U : GPanel C) := prod T.d T.d ∪ prod U.d U.d

theorem grid_iff : pair K z ∈ GridOf T U ↔ FixedEdge T U K z := by
  simp only [GridOf,mem_union,pair_mem_prod,FixedEdge]

include B in
theorem grid_in (T U : GPanel C) : GridOf T U ∈ M :=
  B.space.union (B.space.prod T.view.dom T.view.dom) (B.space.prod U.view.dom U.view.dom)

def Met (M L E A z d e r : ZFSet.{u}) := z ∈ d ∧
  (∀ y ∈ M, y ∈ z → pair z y ∈ L → y ∈ d ∧ (pair z y ∈ e ↔ pair z y ∈ E)) ∧
  ∀ i ∈ M, ∀ u ∈ M, pair i u ∈ A → Lands M u z → pair i u ∈ r

def PriorGrid (T U : GPanel C) (K d e r : ZFSet.{u}) :=
  ∀ z ∈ T.d ∪ U.d, z ∈ K → Met M (GridOf T U) (T.e ∪ U.e) (GPool T U) z d e r

theorem Met.extend {L E} (h : Met M L E A z d e r) (k : Induces f g d e) (l : r ⊆ u) :
    Met M L E A z f g u := by
  refine ⟨k.1 h.1,?_,fun _ a _ b m n => l (h.2.2 _ a _ b m n)⟩
  intro y a m n
  obtain ⟨t,j⟩ := h.2.1 _ a m n
  exact ⟨k.1 t,(k.2 _ h.1 _ t).trans j⟩

theorem PriorGrid.extend (h : PriorGrid T U K d e r) (k : Induces f g d e) (l : r ⊆ u) :
    PriorGrid T U K f g u := fun _ a n => (h _ a n).extend k l

theorem Coherent.edge (h : Coherent T U) (m : x ∈ T.d) (n : y ∈ T.d) :
    pair x y ∈ T.e ∪ U.e ↔ pair x y ∈ T.e := by
  refine ⟨fun z => ?_,fun t => mem_union.mpr (.inl t)⟩
  rcases mem_union.mp z with t|t
  · exact t
  obtain ⟨a,k⟩ := pair_mem_prod.mp (U.view.graph.2.2.1 t)
  exact (h.same _ m _ n a k).mpr t

theorem Coherent.edge_right (h : Coherent T U) (m : x ∈ U.d) (n : y ∈ U.d) :
    pair x y ∈ T.e ∪ U.e ↔ pair x y ∈ U.e := by
  rw [show T.e ∪ U.e = U.e ∪ T.e by ext; simp [or_comm]]
  exact h.symm.edge m n

theorem Graph.symmetric (h : Graph M b a d e) : pair x y ∈ e ↔ pair y x ∈ e := by
  constructor <;> intro t <;> obtain ⟨k,l⟩ := pair_mem_prod.mp (h.2.2.1 t) <;>
    exact (h.2.2.2 _ k).2 _ l t

include B v s in
theorem PriorGrid.past (h : PriorGrid T U K d e r) (t : Coherent T U) (k : GView C p d e r)
    (W : GPanel C) (a : W = T ∨ W = U) :
    Induces d e (Slice K W.d) (EdgeSlice K W.d W.e) ∧ Crop M K W.r ⊆ r := by
  have m (x) (n : x ∈ W.d) : x ∈ T.d ∪ U.d :=
    mem_union.mpr (by rcases a with rfl|rfl; exact .inl n; exact .inr n)
  have l {x y} (i : x ∈ W.d) (j : y ∈ W.d) (o : y ∈ x) (xk : x ∈ K) :
      pair x y ∈ e ↔ pair x y ∈ W.e := by
    have g := h _ (m _ i) xk
    have q : pair x y ∈ GridOf T U := grid_iff.mpr (by
      rcases a with rfl|rfl
      · exact .inl ⟨i,j⟩
      exact .inr ⟨i,j⟩)
    refine (g.2.1 _ (B.transitive W.view.dom j) o q).2.trans ?_
    rcases a with rfl|rfl
    · exact t.edge i j
    exact t.edge_right i j
  refine ⟨⟨fun _ u => (h _ (m _ (mem_sep.mp u).1) (mem_sep.mp u).2).1,?_⟩,?_⟩
  · intro x u y w
    obtain ⟨i,xk⟩ := mem_sep.mp u
    obtain ⟨j,yk⟩ := mem_sep.mp w
    rw [edge_slice_iff xk yk W.view.graph]
    rcases v.second.2.1.2.1.1.2.2 x (W.view.graph.1 i) y (W.view.graph.1 j) with o|rfl|o
    · exact k.graph.symmetric.trans ((l j i o yk).trans W.view.graph.symmetric)
    · exact iff_of_true (k.graph.2.2.2 _ (h _ (m _ i) xk).1).1 (W.view.graph.2.2.2 _ i).1
    exact l i j o xk
  intro y n
  have r := crop_sub M K W.r n
  obtain ⟨i,_,A,_,rfl⟩ := mem_prod.mp (W.view.entries.2.1 r)
  obtain ⟨im,am⟩ := B.unpair (B.transitive W.view.entries.1 r)
  obtain ⟨z,j,d⟩ := (W.view.admits B s r).lands B v.second.1 W.view.graph.1
  obtain ⟨_,_,u,w⟩ := (crop_at B W.view.entries.1).mp n
  have b : pair i A ∈ T.r ∪ U.r := mem_union.mpr (by
    rcases a with rfl|rfl
    · exact .inl r
    exact .inr r)
  exact (h _ (m _ j) (w.unique d ▸ u)).2.2 _ im _ am (mem_union.mpr (.inl b)) d
end IU1634.Internal
