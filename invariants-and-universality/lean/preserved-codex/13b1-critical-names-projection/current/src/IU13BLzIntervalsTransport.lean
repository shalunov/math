import IU13BLzIntervalsExhaust

/-! Both coordinate changes are homeomorphisms for the declared
topologies of the model. The graph tests are conjugated by those maps. -/
namespace IU13B.ModelBT.Line.Intervals
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}} {X Y t r b d P Q i j A D : M.obj}

structure Homeo (M : ZFCModel.{u}) (X t Y r i j : M.obj) : Prop where
  fwd : Cont M X t Y r i
  rev : Cont M Y r X t j
  left : ∀ x, M.mem x X → M.app j (M.app i x) = x
  right : ∀ y, M.mem y Y → M.app i (M.app j y) = y

theorem inverse_relation (hp : M.Product X X P) (hi : M.Map i X Y) (A : M.obj) :
    ∃ W, M.sub W P ∧ SquareInverse M X i A W := by
  obtain ⟨W,w⟩ := M.cut P (push i (M.env A))
    (fun s => ∃ x y u v, s 0 = M.ordered x y ∧ M.atPair (s 1) x u ∧
      M.atPair (s 1) y v ∧ M.atPair (s 2) u v) (by int16410)
  refine ⟨W,fun _ m => ((w _).mp m).1,fun x y hx hy => ?_⟩
  constructor
  · intro a
    obtain ⟨_,x',y',u,v,e,f,g,h⟩ := (w _).mp a
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    rw [map_at hi f,map_at hi g]
    exact h
  · exact fun m => (w _).mpr ⟨(hp _).mpr ⟨x,y,hx,hy,rfl⟩,x,y,_,_,rfl,
      (hi.2 _ hx).2,(hi.2 _ hy).2,m⟩

theorem transport_tests (e : Homeo M X t Y r i j)
    (B : Generated M X t b) (C : Generated M Y r d)
    (w : SquareInverse M X i A D) (sect : Sections M Y d A) (test : Tests M Y r d A) :
    Sections M X b D ∧ Tests M X t b D := by
  constructor
  · intro x hx
    obtain ⟨V,m,k⟩ := sect _ (e.fwd.1.2 _ hx).1
    obtain ⟨U,p,q⟩ := pull B C e.fwd m
    refine ⟨U,p,fun y => (q _).trans (and_congr_right ?_)⟩
    intro hy
    rw [w _ _ hx hy,k]
    exact ⟨And.right,fun a => ⟨(e.fwd.1.2 _ hy).1,a⟩⟩
  · intro g hg
    obtain ⟨f,m,p⟩ := composition e.rev (show Cont M X t X t g from hg)
    obtain ⟨h,n,q⟩ := composition m e.fwd
    obtain ⟨V,v,k⟩ := test h n
    obtain ⟨U,u,z⟩ := pull B C e.fwd v
    refine ⟨U,u,fun x => (z _).trans (and_congr_right ?_)⟩
    intro hx
    have h' := (e.fwd.1.2 _ hx).1
    rw [w _ _ hx (hg.1.2 _ hx).1,k,q _ h',p _ h',e.left _ hx]
    exact ⟨And.right,fun a => ⟨h',a⟩⟩

theorem of_inverse (e : Homeo M X t Y r i j)
    (hp : M.Product X X P) (hq : M.Product Y Y Q) (ha : M.sub A Q)
    (w : SquareInverse M X i A D) (h : BorelSquare M P t D) :
    BorelSquare M Q r A := by
  obtain ⟨U,u,k⟩ := square_pull hq hp e.rev h
  have eq : U = A := by
    apply square_ext hq u.1 ha
    intro x y hx hy
    rw [k _ _ hx hy,w _ _ (e.rev.1.2 _ hx).1 (e.rev.1.2 _ hy).1,e.right x hx,e.right y hy]
  exact eq ▸ u

end IU13B.ModelBT.Line.Intervals
