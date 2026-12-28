import CanvasFit1634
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

theorem Fit.layout (w : g.Fit p q) : ∃ a, Layout a p q ∧ a.Ready g := by
  let U := join V (stages V p) (stages V q)
  let B := join V (vertices V p) (vertices V q)
  have un {D A W} (h : Region V D W) (k : Region V A W) : Region V (join V D A) W :=
    ⟨fun _ m => ((join_iff _ _ _ _).mp m).elim (h.1 _) (k.1 _),join_bound (omegaInf V) h.2 k.2⟩
  have s := un w.left.1.2.1 w.right.1.2.1
  obtain ⟨X,x,u⟩ := g.cross_set s
  let D := join V B X
  have d : Region V D V.omegaTwo := un (un w.left.1.2.2.1 w.right.1.2.2.1) x
  have hp : V.sub (vertices V p) D :=
    fun _ h => (join_iff _ _ _ _).mpr (.inl ((join_iff _ _ _ _).mpr (.inl h)))
  have hq : V.sub (vertices V q) D :=
    fun _ h => (join_iff _ _ _ _).mpr (.inl ((join_iff _ _ _ _).mpr (.inr h)))
  obtain ⟨F,f⟩ := V.defineRel D D (fun x y => Together V p x y ∨ Together V q x y)
    (by unfold Together;slots1634)
  let a : Target V := ⟨U,D,join V (ink V p) (ink V q),F,join V (bits V p) (bits V q)⟩
  have l : Layout a p q := by
    refine ⟨rfl,fun _ _ => join_iff _ _ _ _,?_,fun _ _ => join_iff _ _ _ _,hp,hq⟩
    intro x y
    constructor
    · intro m
      obtain ⟨i,j⟩ := endpoints f.1 m
      exact (f.2 _ _ i j).mp m
    intro m
    obtain ⟨i,j⟩ : V.mem x D ∧ V.mem y D := m.elim
      (fun z => ⟨hp _ z.1,hp _ z.2⟩) (fun z => ⟨hq _ z.1,hq _ z.2⟩)
    exact (f.2 _ _ i j).mpr m
  refine ⟨a,l,s,d,?_,?_,?_,?_⟩
  · intro i x _ _ t
    exact ((l.paint _ _).mp t).elim (w.left.1.2.2.2.2.1 _) (w.right.1.2.2.2.2.1 _)
  · intro i j x hi hj ne ix jx
    exact (join_iff _ _ _ _).mpr (.inr ((u _).mpr ⟨i,j,hi,hj,ne,ix,jx⟩))
  · intro i j x y _ _ ne _ _ ix iy jx jy
    exact ((l.paint _ _).mp ix).elim (fun b => w.crossed l ne b iy jx jy)
      (fun b => w.swap.crossed l.symm ne b iy jx jy)
  intro i x y _ _ _ ix iy h
  exact ((l.fixed _ _).mp h).elim (fun b => w.witness l b ix iy)
    (fun b => w.swap.witness l.symm b ix iy)

theorem Fit.compatible (w : g.Fit p q) : Compatible g.full p q := by
  obtain ⟨a,l,r⟩ := w.layout
  have f := w.owns l
  have u := w.swap.owns l.symm
  obtain ⟨t,h,c,d⟩ := Target.combine r (by
    intro x y e
    exact ((l.fixed _ _).mp e).elim (fun j => ⟨l.left _ j.1,l.left _ j.2⟩)
      (fun j => ⟨l.right _ j.1,l.right _ j.2⟩))
  have all : a.through t V.omegaTwo := fun _ m _ => d _ m
  exact ⟨t,⟨h,w.left,Target.stronger c all f (Canvas.refl _ _) w.left.2.1⟩,
    h,w.right,Target.stronger c all u (Canvas.refl _ _) w.right.2.1⟩

theorem signed (g : System V) : SignedOrder g.full V.omega := by
  obtain ⟨m,w⟩ := g.test_mask
  exact Mask.signed m fun _ _ a b s => (w _ _ a b s).compatible
end System
end Canvas
end
end IU1634.Native
