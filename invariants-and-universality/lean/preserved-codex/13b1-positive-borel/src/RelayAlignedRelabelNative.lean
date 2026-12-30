import RelayAlignedStationaryNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

/-- A map on the issuing model moves each support coordinatewise.
Agreement with the predecessor map is needed only on old subsets
of the critical tuple stock, not on functions from the predecessor. -/
theorem actual_aligned_relabel
    {δ W H κ ℓ θ A R Y j I K Z V₀ E₁ E₂ G W₀ q T f : V.obj}
    {Y' p l : M.obj}
    (e : Inclusion V M) (w : NominalIssuer V δ W H κ ℓ θ A R Y j)
    (ta : V.isTrans A) (tt : V.isTrans T) (fm : V.Map f A T)
    (a : NominalShortEdge V κ ℓ A j I K Z V₀ E₁ E₂ G W₀ q T f)
    (le : Elementary M (e.j Y) Y' l) (ty : M.isTrans Y')
    (low : ∀ u, V.sub u K → M.app p (e.j u) = M.app l (e.j (V.app j u))) :
    ∃ r, NominalOldReading e ℓ I K E₁ p r Y' := by
  obtain ⟨_,N,_,_,_,_,_,_,_,_,_,o,c⟩ := actual_aligned_chosen w ta tt fm a
  have inc : V.sub (V.app W δ) (V.app R θ) := by
    rw [← w.r.agree w.v w.θo (below_top w.δθ) (at_top _ _)]
    exact w.r.mono w.θo (at_top _ _) w.δθ
  have kx := inc _ (w.v.ordinals w.h.1.1 (at_top _ _) _ w.kδ)
  have below : V.mem ℓ (supportCutoff ℓ) :=
    (V.mem_succ _ _).mpr (.inl ((V.mem_succ _ _).mpr (.inl (at_top _ _))))
  have ly := w.ty _ (w.ty _ (w.el.1.2 _ kx).1 _ w.jump) _ below
  have ly' := (e.mem _ _).mpr ly
  have ty₀ := trans_image e w.ty
  have wy : V.mem V.omega Y := w.ty _ ly _ ((ord_mem w.h.1.1 w.ellδ).1 _ w.kell _ w.ωκ)
  have wy' : M.mem M.omega (e.j Y) := e.natural ▸ (e.mem _ _).mpr wy
  have fix := (actual_selected_omega_fixed le ty₀ ty wy').2
  obtain ⟨R₀,rr⟩ := M.relate (e.j ℓ) Y' (M.env l)
    (fun v => M.atPair (v 2) (v 0) (v 1)) (by sets16410)
  change M.Rel (e.j ℓ) Y' R₀ (M.atPair l) at rr
  obtain ⟨r,rm,read⟩ := select rr (fun _ xx => ⟨_,le.1.2 _ (ty₀ _ ly' _ xx)⟩)
  refine ⟨r,rm,?_⟩
  intro s si
  have d := o.seeds.coordinates
  have sy := (e.mem _ _).mpr (w.ty _ (w.el.1.2 _ (inc _ (d.domains.2 _ si).1)).1 _
    (o.sections _ si).1)
  have nw : M.mem (e.j (V.app N s)) M.omega := e.natural ▸ (e.mem _ _).mpr (d.lengths.2 _ si).1
  have sm := lift_map e (d.labels _ si)
  have lm := elementary_literal_map_image le ty₀ ty (ty₀ _ wy' _ nw) ly' sy sm
  rw [fix _ nw] at lm
  refine ⟨M.app l (e.j s),?_,?_⟩
  · have val i (ii : M.mem i (e.j (V.app N s))) :
        M.app (M.app l (e.j s)) i = M.app r (M.app (e.j s) i) := by
      have iw := M.omega_ord.1 _ nw _ ii
      have il := (sm.2 _ ii).1
      have atI := elementary_atPair_image le ty₀ ty sy (ty₀ _ wy' _ iw)
        (ty₀ _ ly' _ il) (sm.2 _ ii).2
      rw [fix _ iw] at atI
      exact (map_at lm atI).trans (map_at le.1 (read _ il))
    intro i b
    constructor
    · intro ib
      have ii := (pair_domain lm ib).1
      rw [← map_at lm ib,val _ ii]
      exact ⟨_,(sm.2 _ ii).2,(rm.2 _ (sm.2 _ ii).1).2⟩
    · rintro ⟨x,ix,xb⟩
      have ii := (pair_domain sm ix).1
      rw [← map_at rm xb,← map_at sm ix,← val _ ii]
      exact (lm.2 _ ii).2
  · intro u uk
    have ux := inc _ (rank_subset_mem w.v c.domain uk)
    rw [a.read₁ _ _ uk,and_iff_right si,low _ uk,
      le.mem_iff sy ((e.mem _ _).mpr (w.el.1.2 _ ux).1),e.mem]

end IU13B2.Dyadic.InternalTree.Loom.RankSets
