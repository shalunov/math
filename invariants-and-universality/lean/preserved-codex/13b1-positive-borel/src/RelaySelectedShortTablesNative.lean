import RelaySelectedChosenIssuerNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- The common domain contains every finite tuple on κ. The unary and
binary tables are derived from the same issuer, with their outputs
restricted to the selected supports and pairs of supports. -/
theorem actual_selected_short_tables {δ W X Y j κ ℓ I O N D P : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (el : Elementary M X Y j) (tx : M.isTrans X) (inc : M.sub (M.app W δ) X)
    (kx : M.mem κ (M.app W δ)) (lx : M.mem ℓ (M.app W δ))
    (c : SelectedCoordinates M ℓ κ I O N D P (M.app W δ)) :
    ∃ K R V E₁ E₂, M.mem K (M.app W δ) ∧ M.mem I (M.app W δ) ∧
      M.mem E₁ (M.app W δ) ∧ M.mem E₂ (M.app W δ) ∧
      (∀ z, M.mem z K ↔ ∃ n, M.mem n M.omega ∧ M.Map z n κ) ∧
      (∀ s, M.mem s I → M.sub (M.app D s) K) ∧
      M.Product K K R ∧ M.Product I I V ∧
      M.Map E₁ (M.power K) (M.power I) ∧
      (∀ B z, M.sub B K → (M.mem z (M.app E₁ B) ↔ M.mem z I ∧ M.mem z (M.app j B))) ∧
      M.Map E₂ (M.power R) (M.power V) ∧
      ∀ B z, M.sub B R → (M.mem z (M.app E₂ B) ↔ M.mem z V ∧ M.mem z (M.app j B)) := by
  have bound {A Z n f : M.obj} (prod : M.Product M.omega A Z)
      (nw : M.mem n M.omega) (fm : M.Map f n A) : M.mem f (M.power Z) := by
    apply (M.laws.power_spec _ _).mpr
    intro z zf
    obtain ⟨i,ii,e⟩ := fm.1 _ zf
    exact (prod _).mpr ⟨i,_,M.omega_ord.1 _ nw _ ii,(fm.2 _ ii).1,e⟩
  obtain ⟨G,g⟩ := M.cartesian M.omega κ
  obtain ⟨H,r⟩ := M.cartesian M.omega ℓ
  have gx := limit_rank_product_object h v (rank_omega_mem h v) kx g
  have hx := limit_rank_product_object h v (rank_omega_mem h v) lx r
  obtain ⟨K,cut⟩ := M.cut (M.power G) (push M.omega (M.env κ))
    (fun q => ∃ n, M.mem n (q 1) ∧ LevyGraph M (q 0) n (q 2))
    (by unfold LevyGraph; sets16410)
  change ∀ z, M.mem z K ↔ M.mem z (M.power G) ∧
    ∃ n, M.mem n M.omega ∧ LevyGraph M z n κ at cut
  have stock z : M.mem z K ↔ ∃ n, M.mem n M.omega ∧ M.Map z n κ := by
    constructor
    · intro zk
      obtain ⟨_,n,nw,graph⟩ := (cut _).mp zk
      exact ⟨n,nw,graph.map⟩
    · rintro ⟨n,nw,zm⟩
      exact (cut _).mpr ⟨bound g nw zm,n,nw,LevyGraph.of_map zm⟩
  have sub s (si : M.mem s I) : M.sub (M.app D s) K := fun z zd =>
    (stock z).mpr ⟨_,(c.lengths.2 _ si).1,(c.stock _ si z).mp zd⟩
  have kr : M.mem K (M.app W δ) := rank_subset_mem v (rank_power_mem h v gx)
    (fun _ zk => ((cut _).mp zk).1)
  have ir : M.mem I (M.app W δ) := rank_subset_mem v (rank_power_mem h v hx)
    (fun _ si => bound r (c.lengths.2 _ si).1 (c.labels _ si))
  obtain ⟨R,rp⟩ := M.cartesian K K
  obtain ⟨V,vp⟩ := M.cartesian I I
  have rx := limit_rank_product_object h v kr kr rp
  have vx := limit_rank_product_object h v ir ir vp
  have pk := rank_power_mem h v kr
  have pr := rank_power_mem h v rx
  obtain ⟨E₁,m₁,read₁⟩ := actual_derived_extender_table (Λ := I) el tx (inc _ pk)
  obtain ⟨E₂,m₂,read₂⟩ := actual_derived_extender_table (Λ := V) el tx (inc _ pr)
  exact ⟨K,R,V,E₁,E₂,kr,ir,rank_map_mem h v pk (rank_power_mem h v ir) m₁,
    rank_map_mem h v pr (rank_power_mem h v vx) m₂,stock,sub,rp,vp,m₁,read₁,m₂,read₂⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
