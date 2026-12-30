import RelaySelectedShortSquaresNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}
open IU13B1.Large.Emb.BisimTest

/-- A constant on the entire tuple stock is accepted at every label.
Its value agrees with the chosen successor arrow because the binary
equality test compares it with the constant on the label's own stock. -/
theorem actual_aligned_constants
    {δ W H κ ℓ θ A R Y j I O N D P F L J Q S T C B f K Z V E₁ E₂ G W₀ q : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W) (θo : M.Ordinal θ) (δθ : M.mem δ θ)
    (ax : M.mem A (M.app W δ))
    (o : SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f)
    (c : SelectedShortCarrier M (M.app W δ) κ A I D S Q B T f j K Z V E₁ E₂ G W₀ q) :
    ∀ g s x, M.mem s I → M.mem x A → SeedConstant M K A g x →
      M.mem (M.ordered g s) W₀ ∧ M.app q (M.ordered g s) = M.app f x := by
  intro g s x si xa cg
  have r := o.rank
  have el := o.strength
  have ty := o.transitive
  have tx := r.trans θo (at_top _ _)
  have inc : M.sub (M.app W δ) (M.app R θ) := by
    rw [← r.agree v θo (below_top δθ) (at_top _ _)]
    exact r.mono θo (at_top _ _) δθ
  have co := o.seeds.coordinates
  have dx := (co.domains.2 _ si).1
  have sub : M.sub (M.app D s) K :=
    fun z zd => (c.tuples z).mpr ⟨_,(co.lengths.2 _ si).1,(co.stock _ si _).mp zd⟩
  have sd := (o.sections _ si).1
  have sk := elementary_sub el ty (inc _ dx) (inc _ c.domain) sub _ sd
  have gg : PartialFunctionOn M K A g K := ⟨fun _ hz => hz,cg.1⟩
  have sec := (c.read₁ _ _ gg.1).mpr ⟨si,sk⟩
  have gs := (c.reps (M.ordered g s)).mpr
    ⟨g,s,_,_,(c.partials _).mpr ⟨_,gg⟩,si,gg,
      (c.table.2 _ ((M.laws.power_spec _ _).mpr gg.1)).2,sec,rfl⟩
  obtain ⟨a,ca⟩ := intrinsic_seed_constant_map (D := M.app D s) xa
  have aa : PartialFunctionOn M K A a (M.app D s) := ⟨sub,ca.1⟩
  have as' := (c.scalar _ si _ (((o.diagrams.rows _ si).2.stock _).mpr ca.1.map)).1
  have jg := actual_selected_constant_image el tx ty (inc _ c.domain) (inc _ ax)
    (inc _ (rank_map_mem h v c.domain ax cg.1.map)) xa cg
  have ja := actual_selected_constant_image el tx ty (inc _ dx) (inc _ ax)
    (inc _ (rank_map_mem h v dx ax ca.1.map)) xa ca
  have same : M.app (M.app j g) s = M.app (M.app j a) s :=
    (map_at jg.1.map (jg.2 _ sk)).trans (map_at ja.1.map (ja.2 _ sd)).symm
  have eq : M.app q (M.ordered g s) = M.app q (M.ordered a s) :=
    (c.atomic _ _ gs as' true).mp
      ((actual_selected_binary h v el tx ty inc c.domain ax c.sourcePairs c.targetPairs
        c.table₂ c.read₂ si si gg aa sk sd true).mpr same)
  exact ⟨gs,eq.trans (c.constants _ si _ _ xa ca)⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
