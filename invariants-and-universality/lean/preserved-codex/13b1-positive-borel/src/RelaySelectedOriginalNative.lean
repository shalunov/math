import RelaySelectedBoundNative
import RelaySelectedCollapseNative
import RelaySelectedEvaluationMountNative
import RelaySelectedDiagonalNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}
open IU13B1.Large.Emb.BisimTest

/-- The original short-extender successor with its scalar presentations. -/
structure SelectedOriginal (M : ZFCModel.{0})
    (Z H κ ℓ θ A R Y j I O N D P F L J Q S T C B f : M.obj) : Prop where
  rank : levels M θ R
  transitive : M.isTrans Y
  strength : Elementary M (M.app R θ) Y j
  fixed : ∀ b, M.mem b κ → M.app j b = b
  agreement : ∀ x, M.mem x (M.app R (supportCutoff ℓ)) → (M.mem x H ↔ M.mem x (M.app j H))
  seeds : SelectedShortSeeds M ℓ κ I O N D P F Z
  sections : ∀ s, M.mem s I → M.mem s (M.app j (M.app D s)) ∧
    SeedSection M j (M.app D s) s (M.app F s)
  diagrams : SelectedDiagram M Z I O D P F A L J Q S
  small : M.mem T Z
  target : M.isTrans T
  mount : ActualDirectedLimitMount M I O L J T C B
  arrow : Elementary M A T f
  constants : ∀ i, M.mem i I → ∀ g x, M.mem x A → SeedConstant M (M.app D i) A g x →
    M.app f x = M.app (M.app B i) (M.app (M.app Q i) g)
  collapse : ∃ U c, M.sub U (M.app j A) ∧ M.Map c U T ∧ M.Onto c U T ∧ M.InjOn c U ∧
    (∀ s, M.mem s I → ∀ g, M.mem g (M.app S s) →
      M.mem (M.app (M.app j g) s) U ∧
      M.app (M.app B s) (M.app (M.app Q s) g) = M.app c (M.app (M.app j g) s)) ∧
    ∀ x, M.mem x A → M.mem (M.app j x) U ∧ M.app f x = M.app c (M.app j x)

theorem actual_selected_original_of_seeds {δ W H κ ℓ A b θ R Y j I O N D P F : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W) (kδ : M.mem κ δ)
    (ωκ : M.mem M.omega κ) (ellδ : M.mem ℓ δ) (θo : M.Ordinal θ) (δθ : M.mem δ θ)
    (ax : M.mem A (M.app W δ)) (tr : M.isTrans A) (a0 : M.mem b A)
    (r : levels M θ R) (ty : M.isTrans Y) (el : Elementary M (M.app R θ) Y j)
    (fixed : ∀ b, M.mem b κ → M.app j b = b)
    (agree : ∀ x, M.mem x (M.app R (supportCutoff ℓ)) → (M.mem x H ↔ M.mem x (M.app j H)))
    (seeds : SelectedShortSeeds M ℓ κ I O N D P F (M.app W δ))
    (sec : ∀ s, M.mem s I → M.mem s (M.app j (M.app D s)) ∧
      SeedSection M j (M.app D s) s (M.app F s)) :
    ∃ L J Q S T C B f, SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f := by
  have tx := r.trans θo (at_top _ _)
  have tw := v.trans h.1.1 (at_top _ _)
  have inc : M.sub (M.app W δ) (M.app R θ) := by
    rw [← r.agree v θo (below_top δθ) (at_top _ _)]
    exact r.mono θo (at_top _ _) δθ
  have kx := v.ordinals h.1.1 (at_top _ _) _ kδ
  have lx := v.ordinals h.1.1 (at_top _ _) _ ellδ
  have fix i iw := fixed i ((ord_mem h.1.1 kδ).1 _ ωκ _ iw)
  have c := seeds.coordinates
  obtain ⟨L,J,Q,S,lm,qm,sm,rows,diag,fac⟩ := actual_selected_factor_diagram
    h v ax tr a0 c seeds.filters seeds.ultra seeds.complete seeds.pull
  have d : SelectedDiagram M (M.app W δ) I O D P F A L J Q S := ⟨lm,qm,sm,rows,diag,fac⟩
  obtain ⟨U,C₀,B₀,sub,mt,ev⟩ := actual_selected_evaluation_mount h v c el tx ty inc
    (inc _ kx) fix ax sec lm qm sm rows diag fac
  have bd i (ii : M.mem i I) : M.sub (M.app L i) (M.app W δ) := tw _ (lm.2 _ ii).1
  obtain ⟨T,u,C,B,um,onto,inj,tt,mount,collapse⟩ :=
    actual_selected_mount_collapse c.order diag lm bd mt
  have small := actual_selected_mount_bound h v kx lx ax c d mount tt
  obtain ⟨f,arrow,constants⟩ := actual_selected_diagonal tw ⟨_,a0⟩ seeds d mount
  have eval s (si : M.mem s I) g (gs : M.mem g (M.app S s)) :
      M.mem (M.app (M.app j g) s) U ∧
      M.app (M.app B s) (M.app (M.app Q s) g) = M.app u (M.app (M.app j g) s) := by
    have qg := ((rows _ si).2.map.2 _ gs).1
    rw [← ev _ si _ gs]
    exact ⟨((mt.stage _ si).1.map.2 _ qg).1,collapse _ si _ qg⟩
  refine ⟨L,J,Q,S,T,C,B,f,
    ⟨r,ty,el,fixed,agree,seeds,sec,d,small,tt,mount,arrow,constants,
      U,u,sub,um,onto,inj,eval,?_⟩⟩
  intro x xa
  obtain ⟨g,cg⟩ := intrinsic_seed_constant_map (D := M.app D M.empty) xa
  have i0 := c.start
  have gs := ((rows _ i0).2.stock _).mpr cg.1.map
  have gx := inc _ (tw _ (sm.2 _ i0).1 _ gs)
  have moved := actual_selected_constant_image el tx ty (inc _ (c.domains.2 _ i0).1)
    (inc _ ax) gx xa cg
  have z := eval _ i0 _ gs
  rw [map_at moved.1.map (moved.2 _ (sec _ i0).1)] at z
  exact ⟨z.1,(constants _ i0 _ _ xa cg).trans z.2⟩

/-- Evaluate every stage in one strength witness and collapse its directed image. -/
theorem actual_selected_original {δ W H κ ℓ A b : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W) (kδ : M.mem κ δ)
    (ωκ : M.mem M.omega κ) (kell : M.mem κ ℓ) (ellδ : M.mem ℓ δ)
    (sc : StrongBelow M δ H κ) (θ : M.obj) (θo : M.Ordinal θ) (δθ : M.mem δ θ)
    (ax : M.mem A (M.app W δ)) (tr : M.isTrans A) (a0 : M.mem b A) :
    ∃ R Y j I O N D P F L J Q S T C B f,
      SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f := by
  obtain ⟨R,Y,j,I,O,N,D,P,F,r,ty,el,fixed,agree,seeds,sec⟩ :=
    actual_selected_strength_seeds h v kδ ωκ kell ellδ sc θ θo δθ
  obtain ⟨L,J,Q,S,T,C,B,f,orig⟩ := actual_selected_original_of_seeds
    h v kδ ωκ ellδ θo δθ ax tr a0 r ty el fixed agree seeds sec
  exact ⟨R,Y,j,I,O,N,D,P,F,L,J,Q,S,T,C,B,f,orig⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
