import RelayAlignedEdgeNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}
open IU13B1.Large.Emb.BisimTest

/-- The fixed issuer and its rank and cutoff data for a predecessor A. -/
structure NominalIssuer (M : ZFCModel.{0}) (δ W H κ ℓ θ A R Y j : M.obj) : Prop where
  h : Inaccessible M δ
  v : levels M δ W
  kδ : M.mem κ δ
  ωκ : M.mem M.omega κ
  kell : M.mem κ ℓ
  ellδ : M.mem ℓ δ
  θo : M.Ordinal θ
  δθ : M.mem δ θ
  r : levels M θ R
  ty : M.isTrans Y
  el : Elementary M (M.app R θ) Y j
  fixed : ∀ b, M.mem b κ → M.app j b = b
  jump : M.mem (supportCutoff ℓ) (M.app j κ)
  inside : M.sub (M.app R (supportCutoff ℓ)) Y
  agree : ∀ x, M.mem x (M.app R (supportCutoff ℓ)) → (M.mem x H ↔ M.mem x (M.app j H))
  ax : M.mem A (M.app W δ)
  a0 : ∃ b, M.mem b A

/-- Mount the selected diagrams on the supplied edge. Rigidity preserves
the original successor, arrow, quotient and every table of representatives. -/
theorem actual_aligned_chosen {δ W H κ ℓ θ A R Y j I K Z V E₁ E₂ G W₀ q U e : M.obj}
    (w : NominalIssuer M δ W H κ ℓ θ A R Y j) (ta : M.isTrans A)
    (tu : M.isTrans U) (em : M.Map e A U)
    (a : NominalShortEdge M κ ℓ A j I K Z V E₁ E₂ G W₀ q U e) :
    ∃ O N D P F L J Q S C B,
      SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S U C B e ∧
      SelectedShortCarrier M (M.app W δ) κ A I D S Q B U e j K Z V E₁ E₂ G W₀ q := by
  obtain ⟨b,ba⟩ := w.a0
  obtain ⟨I',O,N,D,P,F,L,J,Q,S,T,C,B,f,o⟩ :=
    actual_selected_chosen_issuer w.h w.v w.kδ w.ωκ w.kell w.ellδ w.θo w.δθ
      w.r w.ty w.el w.fixed w.jump w.inside w.agree w.ax ta ba
  have kx := w.v.ordinals w.h.1.1 (at_top _ _) _ w.kδ
  have lx := w.v.ordinals w.h.1.1 (at_top _ _) _ w.ellδ
  obtain ⟨K',Z',V',E₁',E₂',G',W',q',c⟩ :=
    actual_selected_short_carrier w.h w.v w.θo w.δθ kx lx w.ax ba o
  obtain ⟨rfl,rfl,rfl⟩ := actual_aligned_edge w.h w.v w.θo w.δθ w.ax tu em o c a
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := actual_aligned_tables o c a
  exact ⟨O,N,D,P,F,L,J,Q,S,C,B,o,c⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
