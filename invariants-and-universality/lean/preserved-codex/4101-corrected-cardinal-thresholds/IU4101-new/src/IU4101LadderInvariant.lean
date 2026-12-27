import IU4101RawUpper
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

theorem everyPull (H : ZF V) {Q Q' a b Z : V}
    (top : emb (row Q a) (row Q' a)) (low : emb (row Q' b) (row Q b))
    (all : Every Q a b Z) : Every Q' a b Z := by
  intro f gf
  obtain ⟨p,gp,ip⟩ := top
  obtain ⟨h,gh,e⟩ := chain H gp gf
  obtain ⟨z,A,hz,c,m⟩ := all _ gh
  obtain ⟨D,d⟩ := graphDomain H gf
  obtain ⟨Y,y⟩ := fiberSet H D f z
  have cy (r : V) : r ∈ Y ↔ row Q' a r ∧ val f r z := (y r).trans (and_congr_left fun _ => d r)
  obtain ⟨q,gq,eq⟩ := restrictGraph (C := el A) (D := el Y) H gp ⟨A,fun _ => Iff.rfl⟩
    (fun x hx => ((c x).mp hx).1) (by
      intro x r hx xr
      obtain ⟨t,xt,tz⟩ := (e _ _).mp ((c _).mp hx).2
      exact (cy r).mpr ⟨(typed gp xr).2,(unique gp xt xr) ▸ tz⟩)
  have j : emb (el A) (el Y) := ⟨q,gq,fun x u v l r => ip x u v
    ((eq x v).mp l).2 ((eq u v).mp r).2⟩
  exact ⟨z,Y,hz,cy,compose H low (compose H m j)⟩

theorem crossTests (H : ZF V) {w a L C E Q L' C' E' Q' : V}
    (hw : omega w) (ha : ord a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (lad' : ladder w a L') (tw' : tower w a L' C' E' Q') :
    Tests Q a ↔ Tests Q' a := by
  have both := actualCrossLadderRows H hw ha lad lad' tw tw' cnt
  have top := both a (.inr rfl)
  unfold Tests
  refine forall_congr' fun b => ?_
  apply forall_congr'
  intro _
  apply forall_congr'
  intro ba
  refine and_congr_right fun _ => forall_congr' fun t => ?_
  apply forall_congr'
  intro cut
  refine forall_congr' fun Z => ?_
  have bb := both b ba
  have tt := both t cut.1
  have ev : Every Q a b Z ↔ Every Q' a b Z :=
    ⟨everyPull H top.1 bb.2,everyPull H top.2 bb.1⟩
  have inc : emb (row Q t) (el Z) ↔ emb (row Q' t) (el Z) :=
    ⟨compose H tt.2,compose H tt.1⟩
  exact iff_congr ev (not_congr inc)
end IU4101.Charts
