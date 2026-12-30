import RelaySelectedComparisonsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

private theorem selected_graph_bound {D U A Z f : M.obj}
    (prod : M.Product U A Z) (sub : M.sub D U) (fm : M.Map f D A) :
    M.mem f (M.power Z) := by
  apply (M.laws.power_spec _ _).mpr
  intro z zf
  obtain ⟨x,xd,eq⟩ := fm.1 _ zf
  exact (prod _).mpr ⟨x,_,sub _ xd,(fm.2 _ xd).1,eq⟩

/-- Bound the support and function coordinates together. The two quotient
maps, first at the support and then into the limit, give a surjection from
this bounded set of representatives onto the transitive target. -/
theorem actual_selected_mount_bound {δ W ℓ K I O N D P F A L J Q S T C B : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (kx : M.mem K (M.app W δ)) (lx : M.mem ℓ (M.app W δ)) (ax : M.mem A (M.app W δ))
    (c : SelectedCoordinates M ℓ K I O N D P (M.app W δ))
    (d : SelectedDiagram M (M.app W δ) I O D P F A L J Q S)
    (mt : ActualDirectedLimitMount M I O L J T C B) (tr : M.isTrans T) :
    M.mem T (M.app W δ) := by
  obtain ⟨U,up⟩ := M.cartesian M.omega ℓ
  obtain ⟨V,vp⟩ := M.cartesian M.omega K
  obtain ⟨Z,zp⟩ := M.cartesian (M.power V) A
  have ux := limit_rank_product_object h v (rank_omega_mem h v) lx up
  have vx := limit_rank_product_object h v (rank_omega_mem h v) kx vp
  have zx := limit_rank_product_object h v (rank_power_mem h v vx) ax zp
  have ns i (ii : M.mem i I) : M.sub (M.app N i) M.omega :=
    M.omega_ord.1 _ (c.lengths.2 _ ii).1
  have ix : M.mem I (M.app W δ) := rank_subset_mem v (rank_power_mem h v ux)
    (fun _ ii => selected_graph_bound up (ns _ ii) (c.labels _ ii))
  have ds i (ii : M.mem i I) : M.sub (M.app D i) (M.power V) :=
    fun _ xd => selected_graph_bound vp (ns _ ii) ((c.stock _ ii _).mp xd)
  have ss i (ii : M.mem i I) : M.sub (M.app S i) (M.power Z) :=
    fun _ fs => selected_graph_bound zp (ds _ ii) (((d.rows _ ii).2.stock _).mp fs)
  obtain ⟨E,ep⟩ := M.cartesian I (M.power Z)
  have ex := limit_rank_product_object h v ix (rank_power_mem h v zx) ep
  obtain ⟨R,rr⟩ := M.cut E (M.env S)
    (fun t => ∃ i f H, t 0 = M.ordered i f ∧ M.atPair (t 1) i H ∧ M.mem f H)
    (by sets16410)
  change ∀ z, M.mem z R ↔ M.mem z E ∧
    ∃ i f H, z = M.ordered i f ∧ M.atPair S i H ∧ M.mem f H at rr
  have rx : M.mem R (M.app W δ) := rank_subset_mem v ex (fun _ zr => ((rr _).mp zr).1)
  obtain ⟨a,ar⟩ := M.relate R T (push Q (M.env B))
    (fun t => ∃ i f q b x, t 0 = M.ordered i f ∧ M.atPair (t 2) i q ∧
      M.atPair (t 3) i b ∧ M.atPair q f x ∧ M.atPair b x (t 1)) (by sets16410)
  change M.Rel R T a (fun z y => ∃ i f q b x, z = M.ordered i f ∧ M.atPair Q i q ∧
    M.atPair B i b ∧ M.atPair q f x ∧ M.atPair b x y) at ar
  obtain ⟨am,_⟩ := ar.map (by
    intro z zr
    obtain ⟨_,i,f,H,rfl,ih,fh⟩ := (rr _).mp zr
    have ii := (pair_domain d.stocks ih).1
    rw [← map_at d.stocks ih] at fh
    have qm := (d.rows _ ii).2.map
    have bm := (mt.stage _ ii).1.map
    have fx := qm.2 _ fh
    have by' := bm.2 _ fx.1
    refine ⟨_,by'.1,⟨i,f,_,_,_,rfl,(d.quotients.2 _ ii).2,(mt.maps.2 _ ii).2,fx.2,by'.2⟩,?_⟩
    rintro y _ ⟨j,g,q,b,x,eq,jq,jb,gx,xy⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    rw [← map_at d.quotients jq] at gx
    rw [← map_at mt.maps jb,← map_at qm gx] at xy
    exact (map_at bm xy).symm)
  refine rank_mem_of_small_transitive_onto h v (rank_member_small h v rx) am ?_ tr
  intro y yt
  obtain ⟨i,x,ii,xl,xy⟩ := mt.cover _ yt
  have row := (d.rows _ ii).2
  obtain ⟨f,fs,fx⟩ := row.onto _ xl
  have ir : M.mem (M.ordered i f) R := (rr _).mpr
    ⟨(ep _).mpr ⟨i,f,ii,ss _ ii _ fs,rfl⟩,i,f,_,rfl,(d.stocks.2 _ ii).2,fs⟩
  refine ⟨_,ir,map_at am ((ar.2 _ _ ir yt).mpr ?_)⟩
  exact ⟨i,f,_,_,x,rfl,(d.quotients.2 _ ii).2,(mt.maps.2 _ ii).2,
    fx ▸ (row.map.2 _ fs).2,xy ▸ ((mt.stage _ ii).1.map.2 _ xl).2⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
