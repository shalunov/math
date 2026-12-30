import IU13BMountNearDuoSheetReaderSquareBank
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
variable {N : M.obj}

theorem square_trace (src : Local M P) (yp : M.mem Y P)
    (fac : Derived.Factor M C Y j d ρ E G Z c)
    (common : M.sub L Z) (fixed : ∀ i, M.mem i L → M.app c i = i)
    (cover : Shelters M P ρ L) (lp : M.mem L P) (inN : M.sub L N)
    (tr : M.isTrans Z) (az : M.mem A Z) (bank : SquareBank M N D A)
    (span : M.sub ρ D) (ir : M.mem i ρ) (oρ : M.Ordinal ρ) :
    AgreeOn M P N i i := by
  have il := cover.2.1 _ ir
  obtain ⟨I,il',prod⟩ := cover.2.2.1.products il il
  intro x sq
  have sub : M.sub x I := fun t tx => (prod t).mpr (sq _ tx)
  refine ⟨fun xp => inN _ (cover.2.2.2.1 _ il' _ xp sub),?_⟩
  intro xn
  have xa : M.mem x A := by
    apply bank x xn
    intro a ax
    obtain ⟨u,v,ui,vi,eq⟩ := sq _ ax
    have lo := oρ.1 _ ir
    exact ⟨u,span _ (lo _ ui),v,span _ (lo _ vi),eq⟩
  exact factor_trace src yp fac common fixed (src.trans _ lp _ il') (cover.1 _ il')
    (tr _ az _ xa) sub
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
