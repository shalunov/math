import RelayWoodinUnboundedBankNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

/-- One actual strength embedding for the entire marked bank, together
with its derived, internally collected sections for a given bounded
family of support carriers. The sections and their projections all
come from this same j and the same interpreted ranks. -/
theorem strength_with_seed_sections
    {V : ZFCModel.{0}} {δ H κ l W C : V.obj}
    (v : levels V δ W) (strong : Strength V δ H κ l)
    (covers : ∀ D, V.mem D C → V.mem (V.power D) (V.app W δ)) :
    ∀ θ, V.Ordinal θ → V.mem δ θ →
      ∃ R N j I F, levels V θ R ∧ V.isTrans N ∧
        Elementary V (V.app R θ) N j ∧
        V.mem H (V.app R θ) ∧ V.mem κ (V.app R θ) ∧
        (∀ i, V.mem i κ → V.app j i = i) ∧ V.mem l (V.app j κ) ∧
        V.sub (V.app R l) N ∧
        (∀ x, V.mem x (V.app R l) → (V.mem x H ↔ V.mem x (V.app j H))) ∧
        SeedTable V (V.app R θ) N j C I F := by
  intro θ ht δθ
  obtain ⟨R,N,j,r,n,e,Hx,kx,fix,le,sub,read⟩ := strong θ ht δθ
  have powerX D (dc : V.mem D C) : V.mem (V.power D) (V.app R θ) := by
    have q := covers _ dc
    rw [← r.agree v ht (below_top δθ) (at_top _ _)] at q
    exact r.mono ht (at_top _ _) δθ _ q
  have tr := r.trans ht (at_top _ _)
  obtain ⟨I,F,table⟩ := same_embedding_seed_family e tr powerX
  exact ⟨R,N,j,I,F,r,n,e,Hx,kx,fix,le,sub,read,table⟩

end IU13B2.Dyadic.InternalTree.Loom
