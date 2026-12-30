import IU13BMountNearDuoSheetReaderLanded
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
open IU13B2.Dyadic.InternalTree.SyntaxAll
theorem factor_trace (src : Local M P) (yp : M.mem Y P)
    (fac : Derived.Factor M C Y j d ρ E G Z c)
    (common : M.sub L Z) (fixed : ∀ i, M.mem i L → M.app c i = i)
    (ap : M.mem A P) (small : M.sub A L) (xz : M.mem x Z) (xa : M.sub x A) :
    M.mem x P := by
  have hit := src.trans _ yp _ (fac.map.2 _ xz).1
  obtain ⟨y,yp',eq⟩ := src.sep ap hit (fun _ a t => M.mem t a) (member M 4 2)
  have same : y = x := by
    apply M.laws.ext
    intro i
    rw [eq]
    constructor
    · rintro ⟨ia,ic⟩
      have il := small _ ia
      have a := fac.member _ _ (common _ il) xz
      rw [fixed _ il] at a
      exact a.mp ic
    · intro ix
      have il := small _ (xa _ ix)
      have a := fac.member _ _ (common _ il) xz
      rw [fixed _ il] at a
      exact ⟨xa _ ix,a.mpr ix⟩
  exact same ▸ yp'
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
