import RelaySelectedChartAtomsNative
import RelaySelectedPartialNative
import RelaySelectedShortTablesNative
import RelaySelectedBinaryNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}
open IU13B1.Large.Emb.BisimTest

/-- The literal partial-function carrier on all internal finite κ-tuples. -/
structure SelectedShortCarrier (M : ZFCModel.{0})
    (X κ A I D S Q B T f j K R V E₁ E₂ H P q : M.obj) : Prop where
  domain : M.mem K X
  labels : M.mem I X
  unary : M.mem E₁ X
  binary : M.mem E₂ X
  tuples : ∀ z, M.mem z K ↔ ∃ n, M.mem n M.omega ∧ M.Map z n κ
  sourcePairs : M.Product K K R
  targetPairs : M.Product I I V
  table : M.Map E₁ (M.power K) (M.power I)
  read₁ : ∀ C z, M.sub C K → (M.mem z (M.app E₁ C) ↔ M.mem z I ∧ M.mem z (M.app j C))
  table₂ : M.Map E₂ (M.power R) (M.power V)
  read₂ : ∀ C z, M.sub C R → (M.mem z (M.app E₂ C) ↔ M.mem z V ∧ M.mem z (M.app j C))
  partials : ∀ g, M.mem g H ↔ ∃ C, PartialFunctionOn M K A g C
  reps : ∀ w, M.mem w P ↔ ShortRepresentative M K A H E₁ I w
  map : M.Map q P T
  onto : M.Onto q P T
  atomic : ∀ w z, M.mem w P → M.mem z P → ∀ b,
    ShortExtenderRead M E₂ w z b ↔ testAt M b (M.app q w) (M.app q z)
  scalar : ∀ s, M.mem s I → ∀ g, M.mem g (M.app S s) →
    M.mem (M.ordered g s) P ∧
    M.app q (M.ordered g s) = M.app (M.app B s) (M.app (M.app Q s) g)
  represented : ∀ g s, M.mem (M.ordered g s) P →
    M.mem s I ∧ ∃ a, M.mem a (M.app S s) ∧
      M.app q (M.ordered g s) = M.app (M.app B s) (M.app (M.app Q s) a)
  constants : ∀ s, M.mem s I → ∀ g x, M.mem x A → SeedConstant M (M.app D s) A g x →
    M.app q (M.ordered g s) = M.app f x

/-- Compute the unary and binary tables from the chosen issuer and
quotient all accepted partial representatives onto the same transitive
successor. Equality and membership are tested by the original E₂ graph. -/
theorem actual_selected_short_carrier
    {δ W H κ ℓ θ A R Y j I O N D P F L J Q S T C B f b : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W) (θo : M.Ordinal θ) (δθ : M.mem δ θ)
    (kx : M.mem κ (M.app W δ)) (lx : M.mem ℓ (M.app W δ))
    (ax : M.mem A (M.app W δ)) (ba : M.mem b A)
    (o : SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f) :
    ∃ K Z V E₁ E₂ G W₀ q, SelectedShortCarrier M (M.app W δ) κ A I D S Q B T f j K Z V E₁ E₂ G W₀ q := by
  have r := o.rank
  have el := o.strength
  have ty := o.transitive
  have tx := r.trans θo (at_top _ _)
  have inc : M.sub (M.app W δ) (M.app R θ) := by
    rw [← r.agree v θo (below_top δθ) (at_top _ _)]
    exact r.mono θo (at_top _ _) δθ
  have fix := (actual_selected_omega_fixed el tx ty (inc _ (rank_omega_mem h v))).2
  have co := o.seeds.coordinates
  have d := o.diagrams
  obtain ⟨K,Z,V,E₁,E₂,kn,ii,e₁,e₂,tuples,sk,zz,vv,em,er,bm,br⟩ :=
    actual_selected_short_tables h v el tx inc kx lx co
  obtain ⟨G,W₀,part,reps⟩ := actual_short_representatives (V := M)
    (κ := K) (A := A) (E₁ := E₁) (Λ := I)
  obtain ⟨U,c,_,cm,_,_,ev,_⟩ := o.collapse
  obtain ⟨U₀,C₀,B₀,_,mt,ev₀⟩ := actual_selected_evaluation_mount h v co el tx ty inc
    (inc _ kx) fix ax o.sections d.models d.quotients d.stocks d.rows d.diagram d.factors
  have get w (ww : M.mem w W₀) :
      ∃ g s D₀, w = M.ordered g s ∧ M.mem s I ∧ PartialFunctionOn M K A g D₀ ∧
        M.mem s (M.app j D₀) := by
    obtain ⟨g,s,D₀,E,_,si,gg,de,se,rfl⟩ := (reps _).mp ww
    rw [← map_at em de] at se
    exact ⟨g,s,D₀,rfl,si,gg,((er _ _ gg.1).mp se).2⟩
  have total s g D₀ (si : M.mem s I) (gg : PartialFunctionOn M K A g D₀)
      (sj : M.mem s (M.app j D₀)) :
      ∃ a, M.mem a (M.app S s) ∧ M.app (M.app j a) s = M.app (M.app j g) s := by
    obtain ⟨a,am,same⟩ := actual_selected_partial h v el tx ty inc kn ax
      (co.domains.2 _ si).1 ba gg sj (o.sections _ si).1
    exact ⟨a,((d.rows _ si).2.stock _).mpr am,same⟩
  have graphs g D₀ (gg : PartialFunctionOn M K A g D₀) :
      M.atPair j g (M.app j g) ∧ M.Map (M.app j g) (M.app j D₀) (M.app j A) := by
    have dx := rank_subset_mem v kn gg.1
    have gx := inc _ (rank_map_mem h v dx ax gg.2.map)
    exact ⟨(el.1.2 _ gx).2,elementary_literal_map_image el tx ty (inc _ dx) (inc _ ax) gx gg.2.map⟩
  obtain ⟨R₀,rel⟩ := M.relate W₀ T (push j (M.env c))
    (fun p => ∃ g s a y, p 0 = M.ordered g s ∧ M.atPair (p 2) g a ∧ M.atPair a s y ∧
      M.atPair (p 3) y (p 1)) (by sets16410)
  change M.Rel W₀ T R₀ (fun w x => ∃ g s a y, w = M.ordered g s ∧ M.atPair j g a ∧
    M.atPair a s y ∧ M.atPair c y x) at rel
  obtain ⟨q,qm,read⟩ := select rel (by
    intro w ww
    obtain ⟨g,s,D₀,rfl,si,gg,sj⟩ := get _ ww
    obtain ⟨a,as',eq⟩ := total _ _ _ si gg sj
    have su := (ev _ si _ as').1
    rw [eq] at su
    obtain ⟨jg,gm⟩ := graphs _ _ gg
    exact ⟨_,(cm.2 _ su).1,g,s,_,_,rfl,jg,(gm.2 _ sj).2,(cm.2 _ su).2⟩)
  have value g s D₀ (ww : M.mem (M.ordered g s) W₀) (gg : PartialFunctionOn M K A g D₀) :
      M.app q (M.ordered g s) = M.app c (M.app (M.app j g) s) := by
    obtain ⟨g',s',u,y,eq,gu,sy,cy⟩ := read _ ww
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    rw [← map_at el.1 gu] at sy
    rw [map_at (graphs _ _ gg).2 sy,map_at cm cy]
  have scalar s (si : M.mem s I) g (gs : M.mem g (M.app S s)) :
      M.mem (M.ordered g s) W₀ ∧
      M.app q (M.ordered g s) = M.app (M.app B s) (M.app (M.app Q s) g) := by
    have gg : PartialFunctionOn M K A g (M.app D s) :=
      ⟨sk _ si,LevyGraph.of_map (((d.rows _ si).2.stock _).mp gs)⟩
    have se := (er _ _ gg.1).mpr ⟨si,(o.sections _ si).1⟩
    have ww := (reps (M.ordered g s)).mpr
      ⟨g,s,_,_,(part _).mpr ⟨_,gg⟩,si,gg,(em.2 _ ((M.laws.power_spec _ _).mpr gg.1)).2,se,rfl⟩
    exact ⟨ww,(value _ _ _ ww gg).trans (ev _ si _ gs).2.symm⟩
  refine ⟨K,Z,V,E₁,E₂,G,W₀,q,
    ⟨kn,ii,e₁,e₂,tuples,zz,vv,em,er,bm,br,part,reps,qm,?_,?_,scalar,?_,?_⟩⟩
  · intro x xt
    obtain ⟨s,y,si,yl,rfl⟩ := o.mount.cover _ xt
    obtain ⟨g,gs,rfl⟩ := (d.rows _ si).2.onto _ yl
    exact ⟨_,scalar _ si _ gs⟩
  · intro w z ww zw test
    obtain ⟨g,s,D₀,rfl,si,gg,sj⟩ := get _ ww
    obtain ⟨l,t,D₁,rfl,ti,ll,tj⟩ := get _ zw
    obtain ⟨a,as',eq₀⟩ := total _ _ _ si gg sj
    obtain ⟨b',bt,eq₁⟩ := total _ _ _ ti ll tj
    have same := actual_selected_chart_atoms co.order d.diagram mt o.mount si ti
      ((d.rows _ si).2.map.2 _ as').1 ((d.rows _ ti).2.map.2 _ bt).1 test
    rw [ev₀ _ si _ as',ev₀ _ ti _ bt,(ev _ si _ as').2,(ev _ ti _ bt).2,eq₀,eq₁] at same
    rw [value _ _ _ ww gg,value _ _ _ zw ll]
    exact (actual_selected_binary h v el tx ty inc kn ax zz vv bm br si ti gg ll sj tj test).trans same
  · intro g s ww
    obtain ⟨g',s',D₀,eq,si,gg,sj⟩ := get _ ww
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    obtain ⟨a,as',ae⟩ := total _ _ _ si gg sj
    refine ⟨si,a,as',?_⟩
    rw [value _ _ _ ww gg,(ev _ si _ as').2,ae]
  · intro s si g x xa cg
    exact (scalar _ si _ (((d.rows _ si).2.stock _).mpr cg.1.map)).2.trans
      (o.constants _ si _ _ xa cg).symm

end IU13B2.Dyadic.InternalTree.Loom.RankSets
