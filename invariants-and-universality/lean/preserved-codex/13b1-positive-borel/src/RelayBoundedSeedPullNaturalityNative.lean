import RelayShortPositionTransferNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets

variable {M : ZFCModel.{0}}

/-- Pullback expressed purely through graph readings in the selected transitive
cut. No set of all ambient functions, or additional tuple object, is needed. -/
def BoundedSeedPull (M : ZFCModel.{0}) (X P f g : M.obj) :=
  ∀ x, M.mem x X → ∀ y, M.mem y X →
    (graphIn M X g x y ↔
      ∃ z, M.mem z X ∧ graphIn M X P x z ∧ graphIn M X f z y)

private theorem bounded_seed_pull_adm (M : ZFCModel.{0}) :
    Adm M (fun X q => BoundedSeedPull M X (q 0) (q 1) (q 2)) := by
  have g := graphIn_adm_wide M 16 2 3 4 (by decide) (by decide) (by decide)
  have p := graphIn_adm_wide M 16 0 3 5 (by decide) (by decide) (by decide)
  have f := graphIn_adm_wide M 16 1 5 4 (by decide) (by decide) (by decide)
  refine ((g.iff ((p.and f).some 5)).all 4 |>.all 3).congr ?_
  intro X q
  simp (disch := decide) only [BoundedSeedPull,Function.update_self,Function.update_of_ne]

theorem bounded_seed_pull_iff {X P f g : M.obj} (tx : M.isTrans X)
    (pX : M.mem P X) (fX : M.mem f X) (gX : M.mem g X) :
    BoundedSeedPull M X P f g ↔ SeedPullFunc M P f g := by
  constructor
  · intro h x y
    constructor
    · intro gg
      have xX := domain_mem_of_graph_in_transitive tx gX gg
      have yX := Emb.edge_mem tx gX gg
      obtain ⟨z,zX,p,f⟩ := (h _ xX _ yX).mp ((graphIn_iff tx gX xX yX).mpr gg)
      exact ⟨z,(graphIn_iff tx pX xX zX).mp p,(graphIn_iff tx fX zX yX).mp f⟩
    · rintro ⟨z,p,f⟩
      have xX := domain_mem_of_graph_in_transitive tx pX p
      have zX := Emb.edge_mem tx pX p
      have yX := Emb.edge_mem tx fX f
      exact (graphIn_iff tx gX xX yX).mp
        ((h _ xX _ yX).mpr ⟨z,zX,(graphIn_iff tx pX xX zX).mpr p,
          (graphIn_iff tx fX zX yX).mpr f⟩)
  · intro h x xX y yX
    constructor
    · intro gg
      obtain ⟨z,p,f⟩ := (h x y).mp ((graphIn_iff tx gX xX yX).mp gg)
      have zX := Emb.edge_mem tx pX p
      exact ⟨z,zX,(graphIn_iff tx pX xX zX).mpr p,(graphIn_iff tx fX zX yX).mpr f⟩
    · rintro ⟨z,zX,p,f⟩
      exact (graphIn_iff tx gX xX yX).mpr ((h x y).mpr
        ⟨z,(graphIn_iff tx pX xX zX).mp p,(graphIn_iff tx fX zX yX).mp f⟩)

theorem elementary_bounded_seed_pull_image {X Y j P f g : M.obj}
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (pX : M.mem P X) (fX : M.mem f X) (gX : M.mem g X)
    (h : SeedPullFunc M P f g) :
    SeedPullFunc M (M.app j P) (M.app j f) (M.app j g) :=
  (bounded_seed_pull_iff ty (el.1.2 _ pX).1 (el.1.2 _ fX).1 (el.1.2 _ gX).1).mp
    ((el.transfer3 (bounded_seed_pull_adm M) pX fX gX).mp
      ((bounded_seed_pull_iff tx pX fX gX).mpr h))

/-- Naturality on the literal prepared scalar quotients. The representing
function and its pullback need only be in the old stage's actual stock. -/
theorem actual_local_scalar_copy_natural
    {X Y p P P' H K T qi qk qi' qk' ni nk a a' : M.obj}
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (pX : M.mem P X) (img : M.app p P = P')
    (hX : M.sub H X) (kX : M.sub K X) (onto : M.Onto qi H T)
    (pulls : ∀ f, M.mem f H → ∃ g, M.mem g K ∧ SeedPullFunc M P f g)
    (old : ∀ f g, M.mem f H → M.mem g K → SeedPullFunc M P f g →
      M.app a (M.app qi f) = M.app qk g)
    (new : ∀ f g, M.mem f H → M.mem g K →
      SeedPullFunc M P' (M.app p f) (M.app p g) →
      M.app a' (M.app qi' (M.app p f)) = M.app qk' (M.app p g))
    (low : ∀ f, M.mem f H → M.app ni (M.app qi f) = M.app qi' (M.app p f))
    (high : ∀ g, M.mem g K → M.app nk (M.app qk g) = M.app qk' (M.app p g)) :
    ∀ x, M.mem x T → M.app nk (M.app a x) = M.app a' (M.app ni x) := by
  intro x xt
  obtain ⟨f,fH,rfl⟩ := onto _ xt
  obtain ⟨g,gK,pull⟩ := pulls _ fH
  have trans := elementary_bounded_seed_pull_image el tx ty pX (hX _ fH) (kX _ gK) pull
  rw [img] at trans
  rw [old _ _ fH gK pull,high _ gK,low _ fH,new _ _ fH gK trans]

end IU13B2.Dyadic.InternalTree.Loom.RankSets
