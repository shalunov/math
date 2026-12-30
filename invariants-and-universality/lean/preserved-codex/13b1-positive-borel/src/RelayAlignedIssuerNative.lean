import RelayAlignedNoRankNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

/-- The original issuer itself supplies a reading of its table after
inclusion, with the literal old support at every index. -/
theorem actual_aligned_issuer_reading
    {δ W H κ ℓ θ A R Y j I K Z V₀ E₁ E₂ G W₀ q T f : V.obj}
    (e : Inclusion V M) (w : NominalIssuer V δ W H κ ℓ θ A R Y j)
    (ta : V.isTrans A) (tt : V.isTrans T) (fm : V.Map f A T)
    (a : NominalShortEdge V κ ℓ A j I K Z V₀ E₁ E₂ G W₀ q T f) :
    M.sub (e.j (V.app W δ)) (e.j (V.app R θ)) ∧
    M.atPair (e.j j) (e.j A) (e.j (V.app j A)) ∧
    ∃ r, NominalOldReading e ℓ I K E₁ (e.j j) r (e.j Y) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,c⟩ := actual_aligned_chosen w ta tt fm a
  have inc : V.sub (V.app W δ) (V.app R θ) := by
    rw [← w.r.agree w.v w.θo (below_top w.δθ) (at_top _ _)]
    exact w.r.mono w.θo (at_top _ _) w.δθ
  have kx := inc _ (w.v.ordinals w.h.1.1 (at_top _ _) _ w.kδ)
  have below : V.mem ℓ (supportCutoff ℓ) :=
    (V.mem_succ _ _).mpr (.inl ((V.mem_succ _ _).mpr (.inl (at_top _ _))))
  have ly := w.ty _ (w.ty _ (w.el.1.2 _ kx).1 _ w.jump) _ below
  have sub := sub_image e (w.ty _ ly)
  obtain ⟨R₀,rr⟩ := M.relate (e.j ℓ) (e.j Y) (M.env M.empty) (fun v => v 0 = v 1)
    (by sets16410)
  change M.Rel (e.j ℓ) (e.j Y) R₀ (fun x y => x = y) at rr
  obtain ⟨r,rm,id⟩ := select rr (fun _ xx => ⟨_,sub _ xx,rfl⟩)
  refine ⟨sub_image e inc,(e.graph _ _ _).mpr (w.el.1.2 _ (inc _ w.ax)).2,r,rm,?_⟩
  intro s si
  have sm := lift_map e (o.seeds.coordinates.labels _ si)
  refine ⟨e.j s,?_,?_⟩
  · intro i y
    constructor
    · intro iy
      have yl := (pair_domain sm iy).2
      exact ⟨y,iy,by simpa only [← id _ yl] using (rm.2 _ yl).2⟩
    · rintro ⟨u,iu,uy⟩
      rw [← map_at rm uy,← id _ (pair_domain rm uy).1]
      exact iu
  · intro b bk
    have bx := inc _ (rank_subset_mem w.v c.domain bk)
    rw [a.read₁ _ _ bk,and_iff_right si,lift_app e w.el.1 bx,e.mem]

end IU13B2.Dyadic.InternalTree.Loom.RankSets
