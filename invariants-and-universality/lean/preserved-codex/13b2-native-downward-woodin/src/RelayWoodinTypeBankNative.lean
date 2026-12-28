import RelayRankTypeBankNative
import RelayWoodinCollapseMovesNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

/-- Apply the same model's Woodin strength directly to the single actual
marked-type bank, preserving its reads at every represented pair in the
specified lower rank. No choice of one unrelated embedding per formula. -/
theorem woodin_preserves_rank_type_bank
    {V : ZFCModel.{0}} {δ I Codes L S a P : V.obj}
    (wood : Woodin V δ)
    (langs : V.Map L I (V.power Codes)) (pairs : V.Product Codes I P) :
    ∃ W, levels V δ W ∧ (V.sub P (V.app W δ) →
    ∃ B H κ, V.Map B I (V.power Codes) ∧ V.sub H P ∧
      (∀ i, V.mem i I → typeTruth V (V.app L i) S a (V.app B i)) ∧
      V.mem κ δ ∧ V.Card κ ∧ V.mem V.omega κ ∧
      ∀ l, V.mem κ l → V.mem l δ → ∀ θ, V.Ordinal θ → V.mem δ θ →
        ∃ R N j, levels V θ R ∧ V.isTrans N ∧ Elementary V (V.app R θ) N j ∧
          V.mem H (V.app R θ) ∧ V.mem κ (V.app R θ) ∧
          (∀ r, V.mem r κ → V.app j r = r) ∧ V.mem l (V.app j κ) ∧
          V.sub (V.app R l) N ∧
          ∀ c i, V.mem (V.ordered c i) (V.app R l) →
            (V.mem (V.ordered c i) (V.app j H) ↔
              V.mem i I ∧ V.mem c (V.app L i) ∧ V.mem (V.ordered c a) S)) := by
  obtain ⟨B,H,m,sub,tt,read⟩ := actual_rank_type_bank langs pairs
  obtain ⟨_,U,hi,st⟩ := wood
  refine ⟨U,hi,fun bounded => ?_⟩
  have hbd : V.sub H (V.app U δ) := fun x hx => bounded x (sub x hx)
  obtain ⟨κ,κδ,κcard,ωκ,strong⟩ := st H hbd
  refine ⟨B,H,κ,m,sub,tt,κδ,κcard,ωκ,?_⟩
  intro l kl ld θ θo dθ
  obtain ⟨R,N,j,r,nt,j₀,hr,kr,fix,le,si,agree⟩ := strong l kl ld θ θo dθ
  exact ⟨R,N,j,r,nt,j₀,hr,kr,fix,le,si,fun c i hit =>
    (agree _ hit).symm.trans (read c i)⟩

end IU13B2.Dyadic.InternalTree.Loom
