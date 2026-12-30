import IU13BMountTermArrow
import RelaySharedCopyReceiversNative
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

/-- Compare the actual anticollapse with the original chart in a fixed
target. This uses the map computed on representative pairs, with the
original issuer and predecessor acting on their own coordinates. -/
theorem Next.mounted_chart (h : Next M (M.app j A) B φ k H' X' j' A s' e D ρ σ)
    (u : OnTerms M Z N P ρ π σ G₀ G j) (g : M.Map G T P)
    (v : ∀ x, M.mem x A → M.app k x = M.app j x)
    (target : Elementary M (M.app j A) q₀ t) :
    ∃ b, Elementary M A q₀ b ∧
      (∀ x, M.mem x A → M.app b x = M.app t (M.app j' (M.app s' x))) ∧
      (∀ x, M.mem x D → M.mem x A → M.app b x = M.app t (M.app j' (M.app σ x))) ∧
      (∀ f a x y, M.mem f Z → M.mem a ρ → M.mem x A →
        M.atPair G₀ (M.ordered f a) x → M.atPair G (M.ordered (M.app π f) (M.app σ a)) y →
          M.app b x = M.app t y) := by
  obtain ⟨w,ew,r⟩ := actual_elementary_composition h.arrow h.elem
  obtain ⟨b,eb,r'⟩ := actual_elementary_composition ew target
  have read x (xa : M.mem x A) := (r' x xa).trans (congrArg (M.app t) (r x xa))
  refine ⟨b,eb,read,?_,?_⟩
  · intro x xd xa
    rw [read _ xa,h.common _ xd]
  intro f a x y fz ar xa old new
  have same := (map_at g (u.read _ _ _ fz ar old)).symm.trans (map_at g new)
  rw [read _ xa,h.commutes _ xa,v _ xa,same]
end IU13B1.Neeman
