import IU891ReverseZF
import IU823Strategies
import IU823Join

/-! The two presentations of play graphs and their internal initial segments. -/

open IU823FO IU823FO.Address Classical
open InvariantsUniversality
open InvariantsUniversality.Internal884
  (MapOn History Strategy edge edge_iff op_spec nat_sub Sub ZF Follows)
noncomputable section

namespace IU891.ReverseAD

universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {M : Model.{u}} {r h a b : M.obj} {f p q : Fn M} {n i : N M}

theorem op_eq (a b : M.obj) :
    Internal884.op a b = M.ordered a b := rfl

theorem edge_mem : edge r a b ↔ M.mem (M.ordered a b) r :=
  edge_iff

theorem read_edge (g : MapOn r a M.omega) (ha : M.mem i.v a) :
    edge r i.v (val M r i).v := by
  obtain ⟨y,hy⟩ := g.2.1 _ ha
  let j : N M := ⟨y,(g.val hy).2⟩
  have e : read M r i.v = j.v :=
    pick_spec (p := M.atPair r i.v) (edge_mem.mp hy)
      (fun z hz => g.2.2 _ _ _ (edge_mem.mpr hz) hy)
  rw [val,e,asN_v]
  exact hy

/-- The full play itself, with no change to its graph. -/
theorem graph_of_play (g : MapOn r M.omega M.omega) : Graph (val M r) r := by
  intro z
  constructor
  · intro hz
    obtain ⟨x,y,hx,_,d⟩ := g.1 z hz
    have e : z = M.ordered x y := op_spec.mp d
    subst z
    let j : N M := ⟨x,hx⟩
    exact ⟨j,congrArg (M.ordered x)
      (g.2.2 _ _ _ (edge_mem.mpr hz) (read_edge (i:=j) g hx))⟩
  · rintro ⟨j,rfl⟩
    exact edge_mem.mp (read_edge (i:=j) g j.ok)

/-- The same totalized reader also reads finite histories. The segment
    predicate includes the domain, even when it is empty. -/
theorem seg_of_map (g : MapOn h n.v M.omega) : Seg (val M h) n h := by
  intro z
  constructor
  · intro hz
    obtain ⟨x,y,hx,_,d⟩ := g.1 z hz
    have e : z = M.ordered x y := op_spec.mp d
    subst z
    let j : N M := ⟨x,nat_sub n.v n.ok _ hx⟩
    exact ⟨j,hx,congrArg (M.ordered x)
      (g.2.2 _ _ _ (edge_mem.mpr hz) (read_edge (i:=j) g hx))⟩
  · rintro ⟨j,hj,rfl⟩
    exact edge_mem.mp (read_edge (i:=j) g hj)

theorem map_of_seg (g : Seg f n h) : MapOn h n.v M.omega := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨j,hj,d⟩ := (g z).mp hz
    exact ⟨_,_,hj,(f j).ok,op_spec.mpr d⟩
  · intro x hx
    let j : N M := ⟨x,nat_sub n.v n.ok _ hx⟩
    exact ⟨_,edge_mem.mpr ((g _).mpr ⟨j,hx,rfl⟩)⟩
  · intro x y z hy hz
    obtain ⟨j,_,e⟩ := (g _).mp (edge_mem.mp hy)
    obtain ⟨k,_,d⟩ := (g _).mp (edge_mem.mp hz)
    obtain ⟨e₁,e₂⟩ := IU823FO.op_inj (M:=M) e
    obtain ⟨d₁,d₂⟩ := IU823FO.op_inj (M:=M) d
    obtain rfl := N.ext (e₁.symm.trans d₁)
    exact e₂.trans d₂.symm

theorem history_iff (h : M.obj) :
    History h ↔ ∃ n, Seg (val M h) n h := by
  constructor
  · rintro ⟨x,hx,g⟩
    exact ⟨⟨x,hx⟩,seg_of_map g⟩
  · rintro ⟨j,g⟩
    exact ⟨_,j.ok,map_of_seg g⟩

theorem seg_sub (g : Seg f n h) (k : Graph f r) : Sub h r := by
  intro z hz
  obtain ⟨j,_,hj⟩ := (g z).mp hz
  exact (k z).mpr ⟨j,hj⟩

/-- Default beyond the actual domain, including the very first unused cell. -/
theorem read_past_end (g : Seg f n h) (hi : n ≤ i) : val M h i = 0 := by
  have e : ¬ ∃ y, M.atPair h i.v y ∧ ∀ z, M.atPair h i.v z → z = y := by
    rintro ⟨y,hy,_⟩
    obtain ⟨j,hj,d⟩ := (g _).mp hy
    obtain rfl := N.ext (IU823FO.op_inj (M:=M) d).1
    exact nlt hi hj
  have k : read M h i.v = M.empty := by
    unfold IU823FO.read pick
    rw [dite_eq_right e]
  rw [val,k]
  exact asN_v (0 : N M)

/-- Even and odd projections of the internal totalized graph. -/
def left (h : M.obj) (i : N M) := val M h (ev i)
def right (h : M.obj) (i : N M) := val M h (S (ev i))

theorem inside_left (h : M.obj) : Inside (left (M:=M) h) := by
  apply graph_exists
  unfold left ev
  fd

theorem inside_right (h : M.obj) : Inside (right (M:=M) h) := by
  apply graph_exists
  unfold right ev
  fd

end IU891.ReverseAD
