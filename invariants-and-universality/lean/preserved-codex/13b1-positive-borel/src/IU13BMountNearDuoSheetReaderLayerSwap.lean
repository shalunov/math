import IU13BMountNearDuoSheetReaderDownTables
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
variable {K' κ : M.obj}

theorem same_layer (old' : LayerRead M C j ρ K) (new' : LayerRead M C j ρ K')
    (nw : M.mem n M.omega) (entry : M.atPair K (M.ordered n S) B) :
    M.atPair K' (M.ordered n S) B := by
  obtain ⟨sc,eq⟩ := old'.read _ nw _ _ entry
  obtain ⟨B',hit⟩ := new'.pick n nw S sc
  have e := (new'.read _ nw _ _ hit).2
  rwa [M.laws.ext B _ (fun x => (eq x).trans (e x).symm)]

theorem replace_layer (old' : LayerRead M C j ρ K) (new' : LayerRead M C j ρ K')
    (tab : SourceTables M P κ ρ E F H K l t) (kin : M.mem K' P) :
    SourceTables M P κ ρ E F H K' l t := by
  refine ⟨tab.crit,tab.supp,tab.unary,tab.binary,tab.ternary,kin,tab.domains,tab.coordinates,
    tab.boolean,tab.normal,⟨?_,?_⟩,?_⟩
  · intro n A nw low code
    obtain ⟨B,e,v⟩ := tab.cylinders.base n A nw low code
    exact ⟨B,same_layer old' new' nw e,v⟩
  · intro i S B A iw hit last
    obtain ⟨D,e,v⟩ := tab.cylinders.step i S B A iw hit last
    exact ⟨D,same_layer old' new' (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ iw)) e,v⟩
  intro A u l ap up lp m n h
  apply tab.complete _ _ _ ap up lp m n
  intro i iw
  obtain ⟨B,e,v⟩ := h i iw
  exact ⟨B,same_layer new' old' iw e,v⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


