import IU13BMountNearDuoSheetReaderRetention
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
variable {π H' γ N Q Q' α' D' : M.obj}

theorem Retention.pad (ret : Retention M δ Z Y H τ π σ)
    (sub : M.sub A Y) (same : H = J)
    (eq : ∀ x, M.mem x A → M.app s x = M.app σ x)
    (cut : RegularCut M P b J A) (db : M.mem δ b) :
    Retention M δ Z A J τ π s := by
  subst J
  rcases ret with all|⟨γ,D,tg,gd,d,fresh,prev⟩
  · exact .inl (fun x xz xa => (all _ xz (sub _ xa)).trans (eq _ xa).symm)
  have gb := cut.hist.ord.1 _ db _ gd
  have inc := (cut.hist.below (at_top _ _) cut.top gb d).2
  refine .inr ⟨γ,D,tg,gd,d,?_,fun x xz xd => (prev _ xz xd).trans (eq _ (inc _ xd)).symm⟩
  intro u ug wu
  obtain ⟨a,ag,g⟩ := fresh _ ug wu
  exact ⟨a,ag,grade_in g sub⟩

theorem Preservation.self (p : Preservation M δ Y H A J ρ L σ s) (tr : M.mem τ ρ) :
    Retention M δ Y A J τ σ s :=
  .inr ⟨ρ,L,tr,p.below,p.right.2.2.1,p.supply,fun _ _ xl => (p.carry _ xl).symm⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


