import IU13BMountNearDuoSheetReaderCovered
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
open IU16410.ZFCModel.Bank13B2
variable {N Q : M.obj}

theorem widen_stock (stock : Bank.Prepared M Z α A X s) (sub : M.sub Z N) :
    Bank.Prepared M N α A X s :=
  ⟨stock.stock,stock.arrow,fun _ ka nc => stock.choose _ ka fun f fz => nc f (sub _ fz)⟩

theorem pad_stock (c : RegularCut M Z α U A) (l : Local M Z) (sub : M.sub Z N)
    (wa : M.mem M.omega α) (small : IU13B2.Dyadic.Count M A)
    (e : Elementary M Z Q j) (q : Stocked M Q) :
    M.mem (M.app j A) Q ∧ ∃ s, Bank.Prepared M N α A (M.app j A) s ∧
      M.mem s (M.app j A) ∧ ∀ k, M.mem k A → M.app s k = M.app j k := by
  obtain ⟨s,h,r⟩ := Bank.first_restriction c wa (local_next l c.hist.height) e q
  have tr := c.hist.transitive (at_top _ _) c.top
  obtain ⟨f,m,o⟩ := onto_of_small small ⟨M.omega,c.ordinals _ wa⟩
  refine ⟨(e.1.2 _ c.inner).1,s,widen_stock h sub,?_,r⟩
  exact h.stock.all_graphs (small_subset h.stock tr small) (fun _ k => k) m o h.arrow.1

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
