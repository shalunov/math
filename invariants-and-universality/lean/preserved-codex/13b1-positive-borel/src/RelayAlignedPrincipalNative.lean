import RelayAlignedSpanNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- The principal evaluation has image exactly on the old seed
values and takes the diagonal to the issuer on A. -/
theorem actual_aligned_principal
    {δ W H κ ℓ θ A R Y j I O N D P F L J Q S T C B f : M.obj}
    (w : NominalIssuer M δ W H κ ℓ θ A R Y j)
    (o : SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f) :
    ∃ k, Elementary M T (M.app j A) k ∧ (∀ x, M.mem x A → M.app k (M.app f x) = M.app j x) ∧
      ∀ s, M.mem s I → ∀ g, M.mem g (M.app S s) →
        M.app k (M.app (M.app B s) (M.app (M.app Q s) g)) = M.app (M.app j g) s := by
  have inc : M.sub (M.app W δ) (M.app R θ) := by
    rw [← w.r.agree w.v w.θo (below_top w.δθ) (at_top _ _)]
    exact w.r.mono w.θo (at_top _ _) w.δθ
  have tr := w.r.trans w.θo (at_top _ _)
  have d := o.seeds.coordinates
  have dx s (si : M.mem s I) := inc _ (d.domains.2 _ si).1
  have sy s (si : M.mem s I) := w.ty _ (w.el.1.2 _ (dx _ si)).1 _ (o.sections _ si).1
  obtain ⟨R₀,rr⟩ := M.relate I Y (M.env M.empty) (fun v => v 0 = v 1) (by sets16410)
  change M.Rel I Y R₀ (fun x y => x = y) at rr
  obtain ⟨Z,zm,id⟩ := select rr (fun _ si => ⟨_,sy _ si,rfl⟩)
  have kx := inc _ (w.v.ordinals w.h.1.1 (at_top _ _) _ w.kδ)
  have fix := (actual_selected_omega_fixed w.el tr w.ty (inc _ (rank_omega_mem w.h w.v))).2
  have proj s t (si : M.mem s I) (ti : M.mem t I) (st : M.atPair O s t) :
      M.app (M.app j (M.app P (M.ordered s t))) (M.app Z t) = M.app Z s := by
    obtain ⟨_,_,_,pm,_⟩ := d.read _ _ si ti st
    have moved := elementary_literal_map_image w.el tr w.ty (dx _ ti) (dx _ si)
      (inc _ (d.projections.2 _ st).1) pm
    have hit := moved.2 _ (o.sections _ ti).1
    rw [← id _ ti,← id _ si]
    exact actual_selected_projection_at_seed w.h w.v d inc w.el tr w.ty kx fix si ti st
      (o.sections _ si).1 (o.sections _ ti).1 hit.1 hit.2
  obtain ⟨k,ke,ev⟩ := actual_aligned_values w.h w.v w.el tr w.ty inc w.ax w.a0 o.seeds
    o.diagrams o.mount zm (fun s si => by rw [← id _ si]; exact o.sections _ si) proj
  refine ⟨k,ke,?_,fun _ si _ gs => by rw [ev _ si _ gs,← id _ si]⟩
  intro x xa
  have si := d.start
  obtain ⟨g,cg⟩ := intrinsic_seed_constant_map (D := M.app D M.empty) xa
  have gx := inc _ (rank_map_mem w.h w.v (d.domains.2 _ si).1 w.ax cg.1.map)
  have cp := actual_selected_constant_image w.el tr w.ty (dx _ si) (inc _ w.ax) gx xa cg
  have gs := ((o.diagrams.rows _ si).2.stock _).mpr cg.1.map
  rw [o.constants _ si _ _ xa cg,ev _ si _ gs,← id _ si,map_at cp.1.map (cp.2 _ (o.sections _ si).1)]

end IU13B2.Dyadic.InternalTree.Loom.RankSets
