import IU13BMountSeparate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

theorem Witnesses.collapse (w : Witnesses M P H) (b : M.sub H P) (p : M.isTrans P) :
    ∃ X g, M.Map g H X ∧ M.Onto g H X ∧ M.InjOn g H ∧ M.isTrans X ∧
      ∀ x y, M.mem x H → M.mem y H →
        (M.mem (M.app g x) (M.app g y) ↔ M.mem x y) := by
  obtain ⟨r,h⟩ := M.relate H H (M.env H) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  change M.Rel H H r M.mem at h
  have wf : InternallyWellFounded M H r := by
    rintro D d ⟨y,yd⟩
    obtain ⟨x,xd,l⟩ := M.laws.foundation D (fun e => M.laws.empty_spec _ (e ▸ yd))
    exact ⟨x,xd,fun z zd zx => l _ ((h.2 _ _ (d _ zd) (d _ xd)).mp zx) zd⟩
  obtain ⟨X,g,m,o,u,t,read⟩ := actual_internal_mostowski wf (by
    intro x y a c ne
    by_cases k : ∃ z, M.mem z x ∧ ¬M.mem z y
    · obtain ⟨z,zh,zx,zy⟩ := w.separate b p _ _ a c k
      exact ⟨z,zh,.inl ⟨(h.2 _ _ zh a).mpr zx,fun e => zy ((h.2 _ _ zh c).mp e)⟩⟩
    have d : ∃ z, M.mem z y ∧ ¬M.mem z x := by
      by_contra f
      apply ne
      exact M.laws.ext _ _ fun z =>
        ⟨fun zx => Classical.byContradiction fun zy => k ⟨z,zx,zy⟩,
         fun zy => Classical.byContradiction fun zx => f ⟨z,zy,zx⟩⟩
    obtain ⟨z,zh,zy,zx⟩ := w.separate b p _ _ c a d
    exact ⟨z,zh,.inr ⟨(h.2 _ _ zh c).mpr zy,fun e => zx ((h.2 _ _ zh a).mp e)⟩⟩)
  exact ⟨X,g,m,o,u,t,fun _ _ x y => (read _ _ x y).trans (h.2 _ _ x y)⟩

theorem Witnesses.anticollapse (w : Witnesses M P H) (b : M.sub H P) (p : M.isTrans P) :
    ∃ X j, M.isTrans X ∧ Elementary M X P j ∧ RangeOf M j X H := by
  obtain ⟨X,g,m,o,u,t,read⟩ := w.collapse b p
  obtain ⟨r,h⟩ := M.relate X P (push H (M.env g))
    (fun s => M.mem (s 1) (s 2) ∧ M.atPair (s 3) (s 1) (s 0)) (by sets16410)
  change M.Rel X P r (fun x y => M.mem y H ∧ M.atPair g y x) at h
  obtain ⟨j,a,e⟩ := select h (by
    intro x xx
    obtain ⟨y,yh,yx⟩ := o _ xx
    exact ⟨y,b _ yh,yh,yx ▸ (m.2 _ yh).2⟩)
  have inv x (xx : M.mem x X) := map_at m (e _ xx).2
  have rng : RangeOf M j X H := by
    intro y
    constructor
    · intro yh
      have sub := (m.2 _ yh).1
      exact ⟨_,sub,u _ _ (e _ sub).1 yh (inv _ sub)⟩
    rintro ⟨x,xx,rfl⟩
    exact (e _ xx).1
  refine ⟨X,j,t,elementary_from_witnesses a ?_ ?_ rng w,rng⟩
  · intro x y xx yx eq
    exact (inv _ xx).symm.trans ((congrArg (M.app g) eq).trans (inv _ yx))
  intro x y xx yx
  have z := read _ _ (e _ xx).1 (e _ yx).1
  rw [inv _ xx,inv _ yx] at z
  exact z.symm
end IU13B1.Neeman
