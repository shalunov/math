import RelaySelectedStrengthSeedsNative
import RelaySelectedOmegaNative
import RelaySelectedProjectionAgreementNative
import RelaySelectedUltraImageNative
import RelaySelectedMeasureImageNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- The target measure is the issuer's image. Its domain and all
projections are the predecessor's images, with the old support indices. -/
theorem actual_selected_seeds_image {δ W η R p X Y a K ℓ I O N D P F : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (h' : Inaccessible M η) (v' : levels M η R)
    (pre : Elementary M (M.app W δ) (M.app R η) p)
    (issuer : Elementary M X Y a) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X) (inc' : M.sub (M.app R η) Y)
    (kx : M.mem K (M.app W δ))
    (seeds : SelectedShortSeeds M ℓ K I O N D P F (M.app W δ))
    (agree : ∀ s, M.mem s I → M.app p (M.app D s) = M.app a (M.app D s)) :
    ∃ D' P' F', SelectedShortSeeds M ℓ (M.app p K) I O N D' P' F' (M.app R η) ∧
      (∀ s, M.mem s I → M.app D' s = M.app p (M.app D s)) ∧
      (∀ z, M.mem z O → M.app P' z = M.app p (M.app P z)) ∧
      ∀ s, M.mem s I → M.app F' s = M.app a (M.app F s) := by
  have fix := (actual_selected_omega_fixed pre (v.trans h.1.1 (at_top _ _))
    (v'.trans h'.1.1 (at_top _ _)) (rank_omega_mem h v)).2
  have wx := inc _ (rank_omega_mem h v)
  obtain ⟨aw,fixa⟩ := actual_selected_omega_fixed issuer tx ty wx
  have c := seeds.coordinates
  obtain ⟨D',P',c',de,pe⟩ := actual_selected_coordinates_image h v h' v' pre fix kx c
  have fm : M.Map F I X := ⟨seeds.filters.1,fun _ si =>
    ⟨inc _ (seeds.filters.2 _ si).1,(seeds.filters.2 _ si).2⟩⟩
  obtain ⟨F',mf,fe⟩ := selected_compose fm issuer.1
  have dx s (si : M.mem s I) := inc _ (c.domains.2 _ si).1
  have dy s (si : M.mem s I) : M.mem (M.app a (M.app D s)) (M.app R η) := by
    rw [← agree _ si,← de _ si]
    exact (c'.domains.2 _ si).1
  have ultra s (si : M.mem s I) := actual_selected_ultra_subsets_image issuer tx ty
    (dx _ si) (fm.2 _ si).1 (seeds.typed _ si) (seeds.ultra _ si)
    (fun _ bd => inc' _ (rank_subset_mem v' (dy _ si) bd))
  have fy s (si : M.mem s I) : M.mem (M.app a (M.app F s)) (M.app R η) :=
    rank_subset_mem v' (rank_power_mem h' v' (dy _ si)) (fun b bf =>
      (M.laws.power_spec _ _).mpr ((ultra _ si).2 b bf))
  refine ⟨D',P',F',⟨c',⟨mf.1,?_⟩,?_,?_,?_,?_⟩,de,pe,fe⟩
  · intro s si
    refine ⟨?_,(mf.2 _ si).2⟩
    rw [fe _ si]
    exact fy _ si
  · intro s si
    rw [de _ si,fe _ si,agree _ si]
    exact (ultra _ si).2
  · intro s si
    rw [de _ si,fe _ si,agree _ si]
    exact (ultra _ si).1
  · intro s si
    rw [de _ si,fe _ si,agree _ si]
    exact actual_selected_omega_intersection_image issuer tx ty (dx _ si) (fm.2 _ si).1
      wx aw (seeds.complete _ si) (fun _ sm =>
        inc' _ (rank_map_mem h' v' (rank_omega_mem h' v') (fy _ si) sm))
  · intro s t si ti edge
    obtain ⟨_,_,_,pm,_⟩ := c.read _ _ si ti edge
    have proj := actual_selected_projection_agreement h v h' v' pre fix kx c
      issuer tx ty inc fixa agree si ti edge
    rw [de _ si,de _ ti,fe _ si,fe _ ti,pe _ edge]
    exact actual_selected_measure_ultra_image issuer tx ty (dx _ si) (dx _ ti)
      (fm.2 _ si).1 (fm.2 _ ti).1 (inc _ (c.projections.2 _ edge).1) pm
      (ultra _ si).1 (ultra _ ti).1 (agree _ si) (agree _ ti) proj (seeds.pull _ _ si ti edge)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
