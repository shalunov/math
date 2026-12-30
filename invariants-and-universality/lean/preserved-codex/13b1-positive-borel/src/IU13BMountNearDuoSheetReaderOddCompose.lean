import IU13BMountNearDuoSheetReaderOddMembers
import IU13BMountNearDuoSheetReaderOddGrow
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
open IU13B2.Dyadic
variable {φ ψ : M.obj → Prop} {ℓ : List Formula} {env : Nat → M.obj}

variable {Q₀ X₀ Z₀ : M.obj}

theorem RowGrowth.trans (old : RowGrowth M W i k g) (next : RowGrowth M W k j h)
    (line : Line M L O J i k g)
    (tx : M.isTrans (M.app L i)) (tk : M.isTrans (M.app L k)) (ty : M.isTrans (M.app L j))
    (el : Elementary M (M.app L k) (M.app L j) h)
    (eq : ∀ x, M.mem x (M.app L i) → M.app f x = M.app h (M.app g x))
    (xi : M.mem (M.app W i) (M.app L i)) (xk : M.mem (M.app W k) (M.app L k))
    (mid : ∃ s t u, M.app W k = M.ordered (M.ordered s t) u) :
    RowGrowth M W i j f := by
  obtain ⟨p,q,r,m⟩ := mid
  obtain ⟨_,qk,rk⟩ := row_parts tk m xk
  intro s t u a b c l d
  obtain ⟨_,ti,ui⟩ := row_parts tx l xi
  obtain ⟨tq,_,ur⟩ := old _ _ _ _ _ _ l m
  obtain ⟨qb,strict,rc⟩ := next _ _ _ _ _ _ m d
  have w := (el.sub_iff tk ty (line.map.2 _ ti).1 qk).mpr tq
  have v := (el.sub_iff tk ty (line.map.2 _ ui).1 rk).mpr ur
  rw [eq _ ti,eq _ ui]
  exact ⟨fun _ x => qb _ (w _ x),fun back => strict (fun _ y => w _ (back _ y)),
    fun _ x => rc _ (v _ x)⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
