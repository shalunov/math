import IU13BMountDeriveNominal
import RelayAlignedBranchNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Derived
variable {I' J' D' C' B' d m a' b' n' δ γ : M.obj}
open IU13B1.RankClock
variable {Signed Ambient Wr : M.obj}

open IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.StemCode

/-- All incoming positions agree at the initial stage. The tree need
not be a line and no external standardness of the index set is used. -/
theorem root_unique (tree : OriginalTreeDiagram M L O J F)
    (root : Elementary M (M.app L M.empty) Q π)
    (p : CopyPosition M L O J π Q M.empty c) : c = π := by
  have zw := M.laws.infinity.1.1
  obtain ⟨f,ff⟩ := tree.arrow _ _ zw zw (.inl rfl)
  have fe := tree.admissible _ _ _ zw zw (.inl rfl) ff
  apply M.map_ext p.2.2.1.1 root.1
  intro x xa
  have co := tree.cocycle _ _ _ _ _ _ zw zw zw (.inl rfl) (.inl rfl) ff ff ff _ xa
  have e := fe.2.1 _ _ xa (fe.1.2 _ xa).1 co
  have a := p.2.2.2 _ _ ff xa
  rw [← e] at a
  exact (map_at root.1 a).symm

theorem Edge.first {D₀ : ZFCModel.{0}} (ι : Inclusion M D₀)
    (edge : Edge M δ W θ κ ρ Signed K R Y j (M.app L M.empty) T f)
    (tree : OriginalTreeDiagram M L O J F)
    (lm : M.Map L M.omega U)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k) :
    let Q := ι.j (M.app j (M.app L M.empty))
    ∃ π u, Elementary D₀ (D₀.app (ι.j L) D₀.empty) Q π ∧
      D₀.sub π (ι.j j) ∧ Elementary D₀ (ι.j T) Q u ∧
      CopyPosition D₀ (ι.j L) (ι.j O) (ι.j J) π Q D₀.empty π ∧
      ∀ c, CopyPosition D₀ (ι.j L) (ι.j O) (ι.j J) π Q (ι.j M.empty) c →
        NominalOldStep ι (M.app L M.empty) T f Q c ∧
        ∀ x, D₀.mem x (ι.j (M.app L M.empty)) → D₀.app u (D₀.app (ι.j f) x) = D₀.app c x := by
  intro Q
  have orig := actual_inclusion_original_tree ι tree lm trans
  obtain ⟨π,u,cp,s,k,eval,_,step⟩ := edge.2.2.2.2 ι
  have root : Elementary D₀ (D₀.app (ι.j L) D₀.empty) Q π := by
    rw [←ι.zero,lift_app ι lm M.laws.infinity.1.1]
    exact cp
  refine ⟨π,u,root,s,k,actual_copy_start orig root,?_⟩
  intro c p
  rw [ι.zero] at p
  rw [root_unique orig root p]
  exact ⟨step,eval⟩
end Derived
end IU13B1.Neeman
