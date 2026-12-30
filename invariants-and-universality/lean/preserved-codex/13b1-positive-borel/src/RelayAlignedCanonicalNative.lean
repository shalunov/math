import RelayAlignedIssuerNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

/-- Both charts for the literal selected issuer. Neither an incoming
chart nor its factorization is supplied. The incoming graph is the
unique restriction of that issuer to the old predecessor. -/
theorem actual_aligned_issuer
    {δ W H κ ℓ θ A R Y j I K Z V₀ E₁ E₂ G W₀ q T f : V.obj}
    (e : Inclusion V M) (w : NominalIssuer V δ W H κ ℓ θ A R Y j)
    (ta : V.isTrans A) (tt : V.isTrans T) (fm : V.Map f A T)
    (a : NominalShortEdge V κ ℓ A j I K Z V₀ E₁ E₂ G W₀ q T f) :
    ∃ c k, Elementary M (e.j A) (e.j (V.app j A)) c ∧ M.sub c (e.j j) ∧
      Elementary M (e.j T) (e.j (V.app j A)) k ∧
      (∀ x, M.mem x (e.j A) → M.app k (M.app (e.j f) x) = M.app c x) ∧
      (∀ u, M.Map u (e.j A) (e.j (V.app j A)) → M.sub u (e.j j) → u = c) ∧
      NominalOldStep e A T f (e.j (V.app j A)) c := by
  obtain ⟨inc,aq,r,read⟩ := actual_aligned_issuer_reading e w ta tt fm a
  have el := actual_inclusion_elementary e w.el
  have tx := trans_image e (w.r.trans w.θo (at_top _ _))
  have ty := trans_image e w.ty
  obtain ⟨k,ke,ev⟩ := actual_aligned_old_factor e w ta tt fm a el tx ty inc read
  rw [map_at el.1 aq] at ke
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,_⟩ := actual_aligned_chosen w ta tt fm a
  obtain ⟨c,ce,sq⟩ := actual_elementary_composition (actual_inclusion_elementary e o.arrow) ke
  have val x (xa : M.mem x (e.j A)) : M.app c x = M.app (e.j j) x := by
    obtain ⟨b,ba,rfl⟩ := (e.members _ _).mp xa
    rw [sq _ xa,lift_app e fm ba,ev _ ba]
  have sub : M.sub c (e.j j) := by
    intro t tc
    obtain ⟨x,xa,rfl⟩ := ce.1.1 _ tc
    rw [val _ xa]
    exact (el.1.2 _ (tx _ (inc _ ((e.mem _ _).mpr w.ax)) _ xa)).2
  refine ⟨c,k,ce,sub,ke,fun _ xa => (sq _ xa).symm,?_,?_⟩
  · intro u um uj
    exact M.map_ext um ce.1 fun _ xa =>
      (map_at el.1 (uj _ (um.2 _ xa).2)).symm.trans (val _ xa).symm
  · exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,a,_,_,_,_,el,tx,ty,inc,aq,sub,read⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
