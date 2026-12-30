import IU13BMountNearDuoSheetReaderRevisitInitial
import IU13BMountNearDuoSheetReaderReturnsBack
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
variable {root mark : M.obj}

theorem Returns.unseal (path : Returns e₁ τ v R Z P f L)
    (stock : Supplies p₀ I₀ E₀ Z)
    (rt : M.atPair a₁.marks (M.ordered M.empty M.empty) root)
    (mt : M.atPair a₁.marks (M.ordered s t) mark)
    (seven : RuleSeven e₁) (kw : M.mem k M.omega) :
    Grant M M.empty M.omega (M.app f Tower) (M.app f a₁.sats) (M.app f e₁.lang)
        (M.app f e₁.payload) (M.app f Catalog) (M.app f Tree) k (M.app f νL)
        (triple M (M.app f νL)) (M.succ k) (M.succ (M.succ k)) (M.app f δ)
        (M.app f e₁.atoms.types) (M.app f e₁.atoms.domain) (M.app f e₁.atoms.arity)
        (M.app f e₁.atoms.high) (M.app f e₁.atoms.cap) (M.app f e₁.atoms.exceeds)
        (M.app f a₁.largest) (M.app f a₁.inside) (M.app f a₁.inacc) (M.app f a₁.stretch)
        root mark X d x y →
      ∃ ξ w, Returned e₁ f Catalog k s t X d x y ξ w := by
  rintro ⟨ξ,sd,ys,ds,w,wt,wd,wa,hh,ch,ex,el,b',_,pb,rb,mb,rfl,eq,rec₀⟩
  have sw := M.laws.infinity.1.2 _ kw
  obtain ⟨dd,orig,dom,ar,pay⟩ := path.recover stock.power sw sd wt pb eq
  have val := map_at e₁.pm pay
  subst b'
  have ent : Entered e₁ f ξ (M.succ k) w := ⟨wt,wd,wa,pb⟩
  obtain ⟨high,cap⟩ := back_checks path.step seven sw orig ent hh ch
  exact ⟨ξ,w,ys,ds,dd,orig,dom,ar,eq,(e₁.auth _ _ _).mpr ⟨_,rt,rb⟩,
    (e₁.auth _ _ _).mpr ⟨_,mt,mb⟩,high,cap,ent,ex,el,rec₀⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

