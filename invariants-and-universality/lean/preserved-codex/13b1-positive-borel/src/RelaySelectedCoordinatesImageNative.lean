import RelaySelectedCoordinatesNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- A represented full function space transfers to the entire function
space on the two images. Every target graph of the required type lies
in the target rank, including graphs outside the range of p. -/
theorem actual_selected_stock_image {δ W η R p D A S : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (h' : Inaccessible M η) (v' : levels M η R)
    (pre : Elementary M (M.app W δ) (M.app R η) p)
    (dx : M.mem D (M.app W δ)) (ax : M.mem A (M.app W δ))
    (sx : M.mem S (M.app W δ)) (st : codes M D A S) :
    codes M (M.app p D) (M.app p A) (M.app p S) := by
  have tx := v.trans h.1.1 (at_top _ _)
  have ty := v'.trans h'.1.1 (at_top _ _)
  have test := elementary_full_function_space pre tx ty dx ax sx st
  intro f
  constructor
  · intro fs
    exact (test _ (ty _ (pre.1.2 _ sx).1 _ fs)).mp fs
  · intro fm
    have fy := rank_map_mem h' v' (pre.1.2 _ dx).1 (pre.1.2 _ ax).1 fm
    exact (test _ fy).mpr fm

/-- Copy the domain and projection rosters over the original support
indices. The same position maps witness every copied comparison, since
their domains and codomains are internal finite lengths fixed by p. -/
theorem actual_selected_coordinates_image {δ W η R p ℓ K I O N D P : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (h' : Inaccessible M η) (v' : levels M η R)
    (pre : Elementary M (M.app W δ) (M.app R η) p)
    (fix : ∀ i, M.mem i M.omega → M.app p i = i)
    (kx : M.mem K (M.app W δ))
    (c : SelectedCoordinates M ℓ K I O N D P (M.app W δ)) :
    ∃ D' P', SelectedCoordinates M ℓ (M.app p K) I O N D' P' (M.app R η) ∧
      (∀ s, M.mem s I → M.app D' s = M.app p (M.app D s)) ∧
      (∀ z, M.mem z O → M.app P' z = M.app p (M.app P z)) := by
  have tx := v.trans h.1.1 (at_top _ _)
  have ty := v'.trans h'.1.1 (at_top _ _)
  have lengthX s (si : M.mem s I) : M.mem (M.app N s) (M.app W δ) :=
    tx _ (rank_omega_mem h v) _ (c.lengths.2 _ si).1
  obtain ⟨D',dm,dr⟩ := selected_compose c.domains pre.1
  obtain ⟨P',pm,pr⟩ := selected_compose c.projections pre.1
  refine ⟨D',P',⟨c.order,c.members,c.edges,c.compare,c.lengths,c.labels,dm,?_,pm,?_⟩,dr,pr⟩
  · intro s si
    have stock := actual_selected_stock_image h v h' v' pre (lengthX _ si) kx
      (c.domains.2 _ si).1 (c.stock _ si)
    rw [fix _ (c.lengths.2 _ si).1] at stock
    rw [dr _ si]
    exact stock
  · intro s t si ti edge
    obtain ⟨r,rm,pos,map,proj⟩ := c.read _ _ si ti edge
    have rx := rank_map_mem h v (lengthX _ si) (lengthX _ ti) rm
    have fixed := elementary_fixes_internal_index_map pre tx ty (lengthX _ si) (lengthX _ ti)
      rx (c.lengths.2 _ si).1 (c.lengths.2 _ ti).1 fix rm
    have px := (c.projections.2 _ edge).1
    have image := elementary_image_seed_projection pre tx ty rx px proj
    rw [fixed] at image
    have moved := elementary_literal_map_image pre tx ty (c.domains.2 _ ti).1
      (c.domains.2 _ si).1 px map
    rw [pr _ edge,dr _ ti,dr _ si]
    exact ⟨r,rm,pos,moved,image⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
