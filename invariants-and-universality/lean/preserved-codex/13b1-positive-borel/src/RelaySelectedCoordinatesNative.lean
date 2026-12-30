import RelaySharedCopyReceiversNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

structure SelectedCoordinates (M : ZFCModel.{0}) (ℓ K I O N D P X : M.obj) : Prop where
  order : CodedDirected M I O
  members : ∀ s, M.mem s I ↔ DistinctFiniteSeed M ℓ s
  edges : ∀ z, M.mem z O → ∃ s t, M.mem s I ∧ M.mem t I ∧ z = M.ordered s t
  compare : ∀ s t, M.mem s I → M.mem t I →
    (M.atPair O s t ↔ ∀ x, RangeSeen M s x → RangeSeen M t x)
  lengths : M.Map N I M.omega
  labels : ∀ s, M.mem s I → M.Map s (M.app N s) ℓ
  domains : M.Map D I X
  stock : ∀ s, M.mem s I → codes M (M.app N s) K (M.app D s)
  projections : M.Map P O X
  read : ∀ s t, M.mem s I → M.mem t I → M.atPair O s t →
    ∃ r, M.Map r (M.app N s) (M.app N t) ∧ SeedPosition M s t r ∧
      M.Map (M.app P (M.ordered s t)) (M.app D t) (M.app D s) ∧
      SeedPositionProjection M r (M.app P (M.ordered s t))

theorem selected_compose {A B C p q : M.obj} (pm : M.Map p A B) (qm : M.Map q B C) :
    ∃ r, M.Map r A C ∧ ∀ x, M.mem x A → M.app r x = M.app q (M.app p x) := by
  obtain ⟨Z,z⟩ := M.cartesian A C
  obtain ⟨r,rm,_,ev⟩ := internal_compose_graph pm qm z
  exact ⟨r,rm,fun _ xx => map_at rm ((ev _ _).mpr ⟨_,(pm.2 _ xx).2,(qm.2 _ (pm.2 _ xx).1).2⟩)⟩

private def CoordRead (M : ZFCModel.{0}) (N D z P : M.obj) :=
  ∃ s t n m U V r, z = M.ordered s t ∧ M.atPair N s n ∧ M.atPair N t m ∧
    M.atPair D s U ∧ M.atPair D t V ∧ LevyGraph M r n m ∧
    SeedPosition M s t r ∧ LevyGraph M P V U ∧ SeedPositionProjection M r P

theorem actual_selected_coordinates {δ W ℓ K G : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (gm : M.Map G M.omega (M.app W δ))
    (st : ∀ n, M.mem n M.omega → SupportStock M n K (M.app G n)) :
    ∃ I O N D P, SelectedCoordinates M ℓ K I O N D P (M.app W δ) ∧
      ∀ s, M.mem s I → M.app D s = M.app G (M.app N s) := by
  obtain ⟨I,O₀,dr,ii,ord⟩ := actual_distinct_short_support_stock (M := M) ℓ
  obtain ⟨O,rr⟩ := M.relate I I (M.env I)
    (fun q => ∀ x, RangeSeen M (q 0) x → RangeSeen M (q 1) x)
    (by unfold RangeSeen; sets16410)
  change M.Rel I I O (fun s t => ∀ x, RangeSeen M s x → RangeSeen M t x) at rr
  have same s t : M.atPair O s t ↔ M.atPair O₀ s t := by
    rw [ord]
    constructor
    · intro st'
      obtain ⟨s',t',si,ti,eq⟩ := rr.1 _ st'
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
      exact ⟨si,ti,(rr.2 _ _ si ti).mp st'⟩
    · exact fun ⟨si,ti,r⟩ => (rr.2 _ _ si ti).mpr r
  have order : CodedDirected M I O := by
    refine ⟨fun _ si => (same _ _).mpr (dr.reflexive _ si),?_,?_⟩
    · exact fun _ _ _ ab bc => (same _ _).mpr (dr.transitive _ _ _ ((same _ _).mp ab) ((same _ _).mp bc))
    · intro s t si ti
      obtain ⟨u,ui,su,tu⟩ := dr.directed _ _ si ti
      exact ⟨u,ui,(same _ _).mpr su,(same _ _).mpr tu⟩
  obtain ⟨R,r⟩ := M.relate I M.omega (M.env ℓ)
    (fun q => LevyGraph M (q 0) (q 1) (q 2)) (by unfold LevyGraph; sets16410)
  change M.Rel I M.omega R (fun s n => LevyGraph M s n ℓ) at r
  obtain ⟨N,nm,nr⟩ := select r (fun _ si => ((ii _).mp si).1)
  obtain ⟨D,dm,de⟩ := selected_compose nm gm
  have stock s (si : M.mem s I) : codes M (M.app N s) K (M.app D s) := by
    rw [de _ si]
    exact fun x => (st _ (nm.2 _ si).1 x).trans supportMap_iff
  obtain ⟨T,tr⟩ := M.relate O (M.app W δ) (push N (M.env D))
    (fun q => CoordRead M (q 2) (q 3) (q 0) (q 1))
    (by unfold CoordRead SeedPositionProjection SeedPullFunc SeedPosition LevyGraph; sets16410)
  change M.Rel O (M.app W δ) T (CoordRead M N D) at tr
  obtain ⟨P,pm,pr⟩ := select tr (by
    intro z zo
    obtain ⟨s,t,si,ti,rfl⟩ := rr.1 _ zo
    obtain ⟨a,am,_,pos⟩ := actual_distinct_seed_positions (nr _ si).map (nr _ ti).map
      ((ii _).mp si).2 ((ii _).mp ti).2 ((rr.2 _ _ si ti).mp zo)
    obtain ⟨b,bm,proj⟩ := actual_short_position_pullback am (stock _ ti) (stock _ si)
    exact ⟨b,rank_map_mem h v (dm.2 _ ti).1 (dm.2 _ si).1 bm,
      s,t,_,_,_,_,a,rfl,(nm.2 _ si).2,(nm.2 _ ti).2,(dm.2 _ si).2,(dm.2 _ ti).2,
      LevyGraph.of_map am,pos,LevyGraph.of_map bm,proj⟩)
  refine ⟨I,O,N,D,P,⟨order,ii,rr.1,rr.2,nm,fun _ si => (nr _ si).map,dm,stock,pm,?_⟩,de⟩
  intro s t _ _ edge
  obtain ⟨s',t',n,m,U,V,a,eq,sn,tm,su,tv,am,pos,bm,proj⟩ := pr _ edge
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  rw [map_at nm sn,map_at nm tm,map_at dm su,map_at dm tv]
  exact ⟨a,am.map,pos,bm.map,proj⟩

theorem SelectedCoordinates.cocycle {ℓ K I O N D P X : M.obj}
    (c : SelectedCoordinates M ℓ K I O N D P X) {s t u : M.obj}
    (si : M.mem s I) (ti : M.mem t I) (ui : M.mem u I)
    (st : M.atPair O s t) (tu : M.atPair O t u) :
    ∀ x, M.mem x (M.app D u) → M.app (M.app P (M.ordered s u)) x =
      M.app (M.app P (M.ordered s t)) (M.app (M.app P (M.ordered t u)) x) := by
  obtain ⟨r,rm,rp,pm,p⟩ := c.read _ _ si ti st
  obtain ⟨r',rm',rp',pm',p'⟩ := c.read _ _ ti ui tu
  obtain ⟨r'',rm'',rp'',pm'',p''⟩ := c.read _ _ si ui (c.order.transitive _ _ _ st tu)
  have co := seed_position_cocycle (c.labels _ si) (c.labels _ ti) (c.labels _ ui)
    rm rm' rm'' rp rp' rp'' ((c.members _).mp ui).2
  exact actual_short_position_projection_cocycle rm rm' rm'' co (c.stock _ si)
    (c.stock _ ti) (c.stock _ ui) pm pm' pm'' p p' p''

end IU13B2.Dyadic.InternalTree.Loom.RankSets
