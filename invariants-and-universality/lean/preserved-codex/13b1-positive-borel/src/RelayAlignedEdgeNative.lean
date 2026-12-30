import RelayAlignedNominalNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Recover the literal successor and arrow of an independently given
edge, including the entire graph of its quotient on partial functions. -/
theorem actual_aligned_edge
    {δ W H κ ℓ θ A R Y j I O N D P F L J Q S T C B f K Z V E₁ E₂ G W₀ q
      I' K' Z' V' E₁' E₂' G' W' q' U e : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W) (θo : M.Ordinal θ) (δθ : M.mem δ θ)
    (ax : M.mem A (M.app W δ)) (tu : M.isTrans U) (em : M.Map e A U)
    (o : SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f)
    (c : SelectedShortCarrier M (M.app W δ) κ A I D S Q B T f j K Z V E₁ E₂ G W₀ q)
    (a : NominalShortEdge M κ ℓ A j I' K' Z' V' E₁' E₂' G' W' q' U e) :
    T = U ∧ f = e ∧ q = q' := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := actual_aligned_tables o c a
  obtain ⟨rfl,rfl⟩ := actual_aligned_rigid o.target tu c.map a.map c.onto a.onto
    (fun w z wp zp => (c.atomic _ _ wp zp false).symm.trans (a.membership _ _ wp zp))
  refine ⟨rfl,M.map_ext o.arrow.1 em ?_,rfl⟩
  intro x xa
  obtain ⟨s,g,si,cg,gy⟩ := a.diagonal _ _ (em.2 _ xa).2
  exact (actual_aligned_constants h v θo δθ ax o c _ _ _ si xa cg).2.symm.trans (map_at c.map gy)

/-- Every edge constructed by the selected issuer has the raw readings,
with constants on the whole critical tuple stock. -/
theorem actual_aligned_nominal
    {δ W H κ ℓ θ A R Y j I O N D P F L J Q S T C B f K Z V E₁ E₂ G W₀ q : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W) (θo : M.Ordinal θ) (δθ : M.mem δ θ)
    (ax : M.mem A (M.app W δ))
    (o : SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f)
    (c : SelectedShortCarrier M (M.app W δ) κ A I D S Q B T f j K Z V E₁ E₂ G W₀ q) :
    NominalShortEdge M κ ℓ A j I K Z V E₁ E₂ G W₀ q T f := by
  refine ⟨o.seeds.coordinates.members,c.tuples,c.sourcePairs,c.targetPairs,c.table,c.read₁,
    c.table₂,c.read₂,c.partials,c.reps,c.map,c.onto,fun _ _ ww zw => c.atomic _ _ ww zw false,?_⟩
  intro x y xy
  have xa := (pair_domain o.arrow.1 xy).1
  obtain ⟨g,cg⟩ := intrinsic_seed_constant_map (D := K) xa
  have si := o.seeds.coordinates.start
  obtain ⟨gs,eq⟩ := actual_aligned_constants h v θo δθ ax o c _ _ _ si xa cg
  refine ⟨_,g,si,cg,?_⟩
  rw [← map_at o.arrow.1 xy,← eq]
  exact (c.map.2 _ gs).2

end IU13B2.Dyadic.InternalTree.Loom.RankSets
