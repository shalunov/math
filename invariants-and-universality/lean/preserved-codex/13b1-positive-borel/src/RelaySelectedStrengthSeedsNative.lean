import RelaySelectedCoordinatesNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}
open IU13B1.Large.Emb.BisimTest

structure SelectedShortSeeds (M : ZFCModel.{0}) (ℓ K I O N D P F X : M.obj) : Prop where
  coordinates : SelectedCoordinates M ℓ K I O N D P X
  filters : M.Map F I X
  typed : ∀ s, M.mem s I → ∀ B, M.mem B (M.app F s) → M.sub B (M.app D s)
  ultra : ∀ s, M.mem s I → SeedUltra M (M.app D s) (M.app F s)
  complete : ∀ s, M.mem s I → SeedOmegaIntersection M (M.app D s) (M.app F s)
  pull : ∀ s t, M.mem s I → M.mem t I → M.atPair O s t →
    SeedPullMeasure M (M.app D s) (M.app D t) (M.app F s) (M.app F t) (M.app P (M.ordered s t))

/-- Read both original labels in the same issuer. -/
theorem actual_selected_projection_at_seed {δ W ℓ K I O N D P X Y j s t w : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (c : SelectedCoordinates M ℓ K I O N D P (M.app W δ))
    (inc : M.sub (M.app W δ) X) (el : Elementary M X Y j)
    (tx : M.isTrans X) (ty : M.isTrans Y) (kx : M.mem K X)
    (fix : ∀ i, M.mem i M.omega → M.app j i = i)
    (si : M.mem s I) (ti : M.mem t I) (st : M.atPair O s t)
    (sj : M.mem s (M.app j (M.app D s))) (tj : M.mem t (M.app j (M.app D t)))
    (wj : M.mem w (M.app j (M.app D s)))
    (tw : M.atPair (M.app j (M.app P (M.ordered s t))) t w) : w = s := by
  obtain ⟨r,rm,pos,_,proj⟩ := c.read _ _ si ti st
  have nat i (ii : M.mem i I) := (v.trans h.1.1 (at_top _ _)) _
    (rank_omega_mem h v) _ (c.lengths.2 _ ii).1
  have rx := inc _ (rank_map_mem h v (nat _ si) (nat _ ti) rm)
  have im := elementary_fixes_internal_index_map el tx ty (inc _ (nat _ si)) (inc _ (nat _ ti))
    rx (c.lengths.2 _ si).1 (c.lengths.2 _ ti).1 fix rm
  have moved := elementary_image_seed_projection el tx ty rx (inc _ (c.projections.2 _ st).1) proj
  rw [im] at moved
  have maps i (ii : M.mem i I) z (zj : M.mem z (M.app j (M.app D i))) :
      M.Map z (M.app N i) (M.app j K) := by
    have dx := inc _ (c.domains.2 _ ii).1
    have m := (elementary_full_function_space el tx ty (inc _ (nat _ ii)) kx dx
      (c.stock _ ii) _ (ty _ (el.1.2 _ dx).1 _ zj)).mp zj
    rwa [fix _ (c.lengths.2 _ ii).1] at m
  exact M.map_ext (maps _ si _ wj) (maps _ si _ sj) fun _ ii =>
    (seed_pull_function_read rm (maps _ ti _ tj) (maps _ si _ wj) (moved _ _ tw) ii).trans
      (seed_position_reads (c.labels _ si) (c.labels _ ti) rm pos _ ii)

theorem actual_selected_table_seeds {δ W κ ℓ θ R Y j G C B T : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W) (kδ : M.mem κ δ)
    (ωκ : M.mem M.omega κ) (θo : M.Ordinal θ) (δθ : M.mem δ θ)
    (r : levels M θ R) (ty : M.isTrans Y) (el : Elementary M (M.app R θ) Y j)
    (gm : M.Map G M.omega (M.app W δ))
    (st : ∀ n, M.mem n M.omega → SupportStock M n κ (M.app G n))
    (rg : ∀ d, M.mem d C ↔ ∃ n, M.mem n M.omega ∧ d = M.app G n)
    (powers : ∀ d, M.mem d C → M.mem (M.power d) (M.app W δ))
    (kx : M.mem κ (M.app R θ)) (fixed : ∀ b, M.mem b κ → M.app j b = b)
    (tab : SeedTable M (M.app R θ) Y j C B T)
    (seeds : ∀ n z, M.mem n M.omega → M.Map z n ℓ →
      M.mem z Y ∧ M.mem z (M.app j (M.app G n)) ∧
      SeedSection M j (M.app G n) z (M.app T (M.ordered (M.app G n) z))) :
    ∃ I O N D P F, SelectedShortSeeds M ℓ κ I O N D P F (M.app W δ) ∧
      ∀ s, M.mem s I → M.mem s (M.app j (M.app D s)) ∧
        SeedSection M j (M.app D s) s (M.app F s) := by
  obtain ⟨I,O,N,D,P,c,de⟩ := actual_selected_coordinates (ℓ := ℓ) h v gm st
  have inc : M.sub (M.app W δ) (M.app R θ) := by
    rw [← r.agree v θo (below_top δθ) (at_top _ _)]
    exact r.mono θo (at_top _ _) δθ
  have tx := r.trans θo (at_top _ _)
  have fix i iw := fixed i ((ord_mem h.1.1 kδ).1 _ ωκ _ iw)
  have dc s (si : M.mem s I) : M.mem (M.app D s) C :=
    (rg _).mpr ⟨_,(c.lengths.2 _ si).1,de _ si⟩
  have seed s (si : M.mem s I) : M.mem s Y ∧ M.mem s (M.app j (M.app D s)) ∧
      SeedSection M j (M.app D s) s (M.app T (M.ordered (M.app D s) s)) := by
    have z := seeds _ _ (c.lengths.2 _ si).1 (c.labels _ si)
    rw [← de _ si] at z
    exact z
  obtain ⟨L,lr⟩ := M.relate I (M.app W δ) (push D (M.env T))
    (fun q => ∃ U z, M.atPair (q 2) (q 0) U ∧ z = M.ordered U (q 0) ∧ M.atPair (q 3) z (q 1))
    (by sets16410)
  change M.Rel I (M.app W δ) L (fun s f => ∃ U z,
    M.atPair D s U ∧ z = M.ordered U s ∧ M.atPair T z f) at lr
  obtain ⟨F,fm,fr⟩ := select lr (by
    intro s si
    obtain ⟨sy,sj,sec⟩ := seed _ si
    have idx := (tab.1 (M.ordered (M.app D s) s)).mpr ⟨_,_,dc _ si,sy,sj,rfl⟩
    exact ⟨_,rank_subset_mem v (powers _ (dc _ si))
      (fun b bf => (M.laws.power_spec _ _).mpr ((sec b).mp bf).1),
      _,_,(c.domains.2 _ si).2,rfl,(tab.2.1.2 _ idx).2⟩)
  have fe s (si : M.mem s I) : M.app F s = M.app T (M.ordered (M.app D s) s) := by
    obtain ⟨U,z,su,rfl,bf⟩ := fr _ si
    rw [map_at c.domains su]
    exact (map_at tab.2.1 bf).symm
  have sec s (si : M.mem s I) : SeedSection M j (M.app D s) s (M.app F s) := by
    rw [fe _ si]
    exact (seed _ si).2.2
  refine ⟨I,O,N,D,P,F,⟨c,fm,?_,?_,?_,?_⟩,
    fun _ si => ⟨(seed _ si).2.1,sec _ si⟩⟩
  · exact fun _ si b bf => ((sec _ si b).mp bf).1
  · intro s si
    obtain ⟨U,us,whole,proper,up,meet,compl⟩ :=
      derived_seed_finite el tx ty (inc _ (powers _ (dc _ si))) (seed _ si).2.1
    rw [← us.unique (sec _ si)]
    exact ⟨⟨whole,proper,up,meet⟩,compl⟩
  · intro s si
    exact derived_seed_omega_intersection el tx ty (inc _ (rank_omega_mem h v))
      (inc _ (c.domains.2 _ si).1) (seed _ si).2.1 (sec _ si) (fixed _ ωκ) fix
      (fun _ sm => inc _ (rank_map_mem h v (rank_omega_mem h v) (fm.2 _ si).1 sm))
  · intro s t si ti edge
    obtain ⟨_,_,_,pm,_⟩ := c.read _ _ si ti edge
    obtain ⟨w,wj,tw,co⟩ := tab.coherent_projection el tx ty (fun _ dc' => inc _ (powers _ dc'))
      (dc _ ti) (dc _ si) (inc _ (c.projections.2 _ edge).1) pm (seed _ ti).2.1
    have ws := actual_selected_projection_at_seed h v c inc el tx ty kx fix si ti edge
      (seed _ si).2.1 (seed _ ti).2.1 wj tw
    subst w
    rw [fe _ si,fe _ ti]
    intro A A' sub test
    obtain ⟨Z,zz,iff⟩ := co _ sub
    have eq : Z = A' := M.laws.ext _ _ (fun x => (zz x).trans (test x).symm)
    subst Z
    exact iff.symm

/-- Select all sections from the one strength witness, including the
comparison for every inclusion of the model's finite distinct supports. -/
theorem actual_selected_strength_seeds {δ W H κ ℓ : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W) (kδ : M.mem κ δ)
    (ωκ : M.mem M.omega κ) (kell : M.mem κ ℓ) (ellδ : M.mem ℓ δ)
    (sc : StrongBelow M δ H κ) (θ : M.obj) (θo : M.Ordinal θ) (δθ : M.mem δ θ) :
    ∃ R Y j I O N D P F, levels M θ R ∧ M.isTrans Y ∧ Elementary M (M.app R θ) Y j ∧
      (∀ b, M.mem b κ → M.app j b = b) ∧
      (∀ x, M.mem x (M.app R (supportCutoff ℓ)) → (M.mem x H ↔ M.mem x (M.app j H))) ∧
      SelectedShortSeeds M ℓ κ I O N D P F (M.app W δ) ∧
      ∀ s, M.mem s I → M.mem s (M.app j (M.app D s)) ∧
        SeedSection M j (M.app D s) s (M.app F s) := by
  obtain ⟨R,Y,j,G,C,B,T,r,ty,el,gm,st,rg,powers,kx,fixed,tab,read,seeds⟩ :=
    strength_all_finite_seeds_at_cutoff h v kδ ωκ kell ellδ sc θ θo δθ
  obtain ⟨I,O,N,D,P,F,family,sections⟩ := actual_selected_table_seeds
    h v kδ ωκ θo δθ r ty el gm st rg powers kx fixed tab seeds
  exact ⟨R,Y,j,I,O,N,D,P,F,r,ty,el,fixed,read,family,sections⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
