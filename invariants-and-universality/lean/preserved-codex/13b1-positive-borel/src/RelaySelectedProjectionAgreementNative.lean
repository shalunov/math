import RelaySelectedCoordinatesImageNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Agreement on the selected domains forces agreement on every projection.
Each issuer fixes the finite position map. The two projection graphs are
then determined by evaluation on the same full tuple stock. -/
theorem actual_selected_projection_agreement {δ W η R p ℓ K I O N D P X Y a : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (h' : Inaccessible M η) (v' : levels M η R)
    (pre : Elementary M (M.app W δ) (M.app R η) p)
    (fix : ∀ i, M.mem i M.omega → M.app p i = i)
    (kx : M.mem K (M.app W δ))
    (c : SelectedCoordinates M ℓ K I O N D P (M.app W δ))
    (issuer : Elementary M X Y a) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (M.app W δ) X)
    (fixa : ∀ i, M.mem i M.omega → M.app a i = i)
    (agree : ∀ i, M.mem i I → M.app p (M.app D i) = M.app a (M.app D i))
    {s t : M.obj} (si : M.mem s I) (ti : M.mem t I) (st : M.atPair O s t) :
    M.app p (M.app P (M.ordered s t)) = M.app a (M.app P (M.ordered s t)) := by
  have tw := v.trans h.1.1 (at_top _ _)
  have tr := v'.trans h'.1.1 (at_top _ _)
  have lengthW i (ii : M.mem i I) : M.mem (M.app N i) (M.app W δ) :=
    tw _ (rank_omega_mem h v) _ (c.lengths.2 _ ii).1
  have stock i (ii : M.mem i I) :
      codes M (M.app N i) (M.app p K) (M.app p (M.app D i)) := by
    have img := actual_selected_stock_image h v h' v' pre (lengthW _ ii) kx
      (c.domains.2 _ ii).1 (c.stock _ ii)
    rw [fix _ (c.lengths.2 _ ii).1] at img
    exact img
  obtain ⟨r,rm,_,pm,proj⟩ := c.read _ _ si ti st
  have rW := rank_map_mem h v (lengthW _ si) (lengthW _ ti) rm
  have pw := (c.projections.2 _ st).1
  have dsW := (c.domains.2 _ si).1
  have dtW := (c.domains.2 _ ti).1
  have rp := elementary_fixes_internal_index_map pre tw tr (lengthW _ si) (lengthW _ ti)
    rW (c.lengths.2 _ si).1 (c.lengths.2 _ ti).1 fix rm
  have ra := elementary_fixes_internal_index_map issuer tx ty
    (inc _ (lengthW _ si)) (inc _ (lengthW _ ti)) (inc _ rW)
    (c.lengths.2 _ si).1 (c.lengths.2 _ ti).1 fixa rm
  have pp := elementary_image_seed_projection pre tw tr rW pw proj
  have pa := elementary_image_seed_projection issuer tx ty (inc _ rW) (inc _ pw) proj
  rw [rp] at pp
  rw [ra] at pa
  have mp := elementary_literal_map_image pre tw tr dtW dsW pw pm
  have ma := elementary_literal_map_image issuer tx ty (inc _ dtW) (inc _ dsW) (inc _ pw) pm
  rw [← agree _ ti,← agree _ si] at ma
  apply M.map_ext mp ma
  intro u ut
  have um := (stock _ ti _).mp ut
  have lp := (stock _ si _).mp (mp.2 _ ut).1
  have la := (stock _ si _).mp (ma.2 _ ut).1
  apply M.map_ext lp la
  intro i ii
  exact (seed_pull_function_read rm um lp (pp _ _ (mp.2 _ ut).2) ii).trans
    (seed_pull_function_read rm um la (pa _ _ (ma.2 _ ut).2) ii).symm

end IU13B2.Dyadic.InternalTree.Loom.RankSets
