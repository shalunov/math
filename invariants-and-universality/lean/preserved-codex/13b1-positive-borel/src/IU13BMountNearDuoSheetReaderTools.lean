import IU13BMountNearDuoSheetReaderLiftLicense
import IU13BMountNearDuoSheetReaderLicensed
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
def tools (p₀ : Policy e₁ Clock νH) (I₀ E₀ U : M.obj) :=
  request p₀ I₀ E₀ (M.ordered a₁.var (M.ordered (M.app W M.omega) (M.ordered (M.power a₁.PP) (M.ordered (Frame.child M) (M.ordered (Frame.masks M) (M.ordered a₁.enc (M.ordered a₁.main U)))))))

structure Supplies (p₀ : Policy e₁ Clock νH) (I₀ E₀ Z : M.obj)  : Prop extends Resources p₀ I₀ E₀ Z where
  m0 : M.mem a₁.var Z
  m1 : M.mem (M.app W M.omega) Z
  m2 : M.mem (M.power a₁.PP) Z
  m3 : M.mem (Frame.child M) Z
  m4 : M.mem (Frame.masks M) Z
  m5 : M.mem a₁.enc Z
  m6 : M.mem a₁.main Z

theorem supplies (cf : M.Cofinality μ μ) (lev : levels M μ V)
    (dt : M.mem δ θ) (tm : M.mem θ μ)
    (full : M.mem (tools p₀ I₀ E₀ U) (M.app V μ)) :
    Supplies p₀ I₀ E₀ (M.app V μ) ∧ M.mem U (M.app V μ) := by
  have tx := lev.trans cf.1.1 (at_top _ _)
  obtain ⟨stock,q⟩ := resources cf lev dt tm full
  obtain ⟨m0,q⟩ := ordered_parts tx q
  obtain ⟨m1,q⟩ := ordered_parts tx q
  obtain ⟨m2,q⟩ := ordered_parts tx q
  obtain ⟨m3,q⟩ := ordered_parts tx q
  obtain ⟨m4,q⟩ := ordered_parts tx q
  obtain ⟨m5,q⟩ := ordered_parts tx q
  obtain ⟨m6,q⟩ := ordered_parts tx q
  exact ⟨⟨stock,m0,m1,m2,m3,m4,m5,m6⟩,q⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
