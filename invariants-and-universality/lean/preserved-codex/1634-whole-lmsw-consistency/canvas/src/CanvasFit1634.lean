import CanvasTests1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Canvas
open Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

variable {X Y Z H C R S L F O W u j m x y z : V.obj}
namespace System
variable {g : System V}

def Together (V : ZFCModel.{0}) (p x y : V.obj) :=
  V.mem x (vertices V p) ∧ V.mem y (vertices V p)

structure Layout (a : Target V) (p q : V.obj) : Prop where
  stages : a.S = join V (Canvas.stages V p) (Canvas.stages V q)
  paint : ∀ i x, V.atPair a.P i x ↔ V.atPair (ink V p) i x ∨ V.atPair (ink V q) i x
  fixed : ∀ x y, V.atPair a.F x y ↔ Together V p x y ∨ Together V q x y
  edge : ∀ x y, V.atPair a.E x y ↔ V.atPair (bits V p) x y ∨ V.atPair (bits V q) x y
  left : V.sub (vertices V p) a.D
  right : V.sub (vertices V q) a.D

variable {a : Target V}

theorem Layout.symm (l : Layout a p q) : Layout a q p :=
  ⟨by rw [l.stages];apply V.laws.ext;intro z;rw [join_iff,join_iff,or_comm],
    fun _ _ => (l.paint _ _).trans or_comm,fun _ _ => (l.fixed _ _).trans or_comm,
    fun _ _ => (l.edge _ _).trans or_comm,l.right,l.left⟩

theorem Fit.owns (w : g.Fit p q) (l : Layout a p q) : a.contains p := by
  refine ⟨?_,l.left,?_,fun _ _ hx hy => (l.fixed _ _).mpr (.inl ⟨hx,hy⟩),?_⟩
  · rw [l.stages];exact fun _ h => (join_iff _ _ _ _).mpr (.inl h)
  · intro i x hi hx
    rw [l.paint]
    refine ⟨Or.inl,fun j => j.elim id ?_⟩
    intro h
    have b := w.right.1.pt h
    exact (w.marks _ _ hi b.1 hx b.2).mpr h
  intro i x hi hx
  rw [l.edge]
  refine ⟨Or.inl,fun j => j.elim id ?_⟩
  intro h
  have b := w.right.1.ed h
  exact (w.edges _ _ hi b.1 hx b.2).mpr h

theorem Fit.other (w : g.Fit p q) (l : Layout a p q)
    (e : V.atPair a.P i x) (t : V.atPair a.P i y) (n : ¬V.mem i (stages V p)) :
    V.atPair (ink V q) i x ∧ V.atPair (ink V q) i y :=
  ⟨((l.paint _ _).mp e).resolve_left (fun f => n (w.left.1.pt f).1),
    ((l.paint _ _).mp t).resolve_left (fun f => n (w.left.1.pt f).1)⟩

theorem Fit.witness (w : g.Fit p q) (l : Layout a p q) (h : Together V p x y)
    (e : V.atPair a.P i x) (t : V.atPair a.P i y) :
    ∃ u, g.full.valid u ∧ a.contains u ∧ V.atPair (ink V u) i x ∧ V.atPair (ink V u) i y := by
  by_cases n : V.mem i (stages V p)
  · have a := w.owns l
    exact ⟨_,w.left,a,(a.2.2.1 _ _ n h.1).mpr e,(a.2.2.1 _ _ n h.2).mpr t⟩
  exact ⟨_,w.right,w.swap.owns l.symm,w.other l e t n⟩

theorem Fit.crossed (w : g.Fit p q) (l : Layout a p q) (n : i ≠ j)
    (ix : V.atPair (ink V p) i x) (iy : V.atPair a.P i y)
    (jx : V.atPair a.P j x) (jy : V.atPair a.P j y) : V.atPair a.F x y := by
  have hx := (w.left.1.pt ix).2
  by_contra no
  have ny : ¬V.mem y (vertices V p) := fun hy => no ((l.fixed _ _).mpr (.inl ⟨hx,hy⟩))
  have right {k} (m : V.atPair a.P k y) : V.atPair (ink V q) k y :=
    ((l.paint _ _).mp m).resolve_left fun c => ny (w.left.1.pt c).2
  have yq := (w.right.1.pt (right iy)).2
  have nx : ¬V.mem x (vertices V q) := fun xq => no ((l.fixed _ _).mpr (.inr ⟨xq,yq⟩))
  have jxp := ((l.paint _ _).mp jx).resolve_right fun c => nx (w.right.1.pt c).2
  have o : Cross V g.R (stages V q) x :=
    ⟨i,j,(w.right.1.pt (right iy)).1,(w.right.1.pt (right jy)).1,n,
      w.left.1.2.2.2.2.1 _ ix,w.left.1.2.2.2.2.1 _ jxp⟩
  exact nx ((w.same _ (w.left.1.2.2.1.1 _ hx) (.inl hx) (.inr o)).mp hx)
end System
end Canvas
end
end IU1634.Native
