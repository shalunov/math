import IU13BMountNearDuoSheetReaderRegularSeries
import IU13BMountNearDuoSheetReaderChartGrade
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
variable {Λ Ψ Δ Ξ Φ Φ' Ω' Υ P₀ Q X₀ Y₀ A₀ B₀ Q₀ W₁ R₀ U₀ V₀ Y' : M.obj}


variable {π : M.obj}
open Rule5.Scope

structure Scale (M : ZFCModel.{0}) (δ H k l g : M.obj) : Prop where
  domain : M.Ordinal k
  bound : ∀ x, M.mem x H → M.Ordinal x → M.mem x k
  target : M.Cofinality l l
  rising : Rising M δ k l g

theorem scale_exists (ok : DefaultEmpty M) (od : M.Ordinal δ) (H : M.obj) :
    ∃ k l g, Scale M δ H k l g := by
  obtain ⟨k,cf,_,bd⟩ := containing_regular od H
  obtain ⟨l,r,_,g,m⟩ := height_exists ok od cf.1.1
  exact ⟨_,_,_,cf.1.1,bd,r,m⟩

def TallScores (M : ZFCModel.{0}) (δ D r : M.obj) :=
  ∀ t, M.mem t D → M.Cofinality (M.app r t) (M.app r t) ∧ M.mem δ (M.app r t)

theorem Scale.extend (sc : Scale M δ H k l g) (ah : M.mem α H)
    (m : Marking M D E α r) :
    ∃ y, Marking M D E l y ∧ TallScores M δ D y := by
  have ak := sc.bound _ ah m.1
  have sub := sc.domain.1 _ ak
  have wide : M.Map r D k := ⟨m.2.1.1,fun t td =>
    ⟨sub _ (m.2.1.2 _ td).1,(m.2.1.2 _ td).2⟩⟩
  obtain ⟨y,map,ev⟩ := IU13B.ModelBT.Wadge.Rank.compose_map wide sc.rising.1
  refine ⟨y,⟨sc.target.1.1,map,?_⟩,?_⟩
  · intro t u a b tu ta ub
    have td := (pair_domain map ta).1
    have ud := (pair_domain map ub).1
    rw [←map_at map ta,←map_at map ub,ev _ td,ev _ ud]
    exact sc.rising.2.2 _ _ (wide.2 _ ud).1 (wide.2 _ td).1
      (m.2.2 _ _ _ _ tu (wide.2 _ td).2 (wide.2 _ ud).2)
  intro t td
  rw [ev _ td]
  exact sc.rising.2.1 _ (wide.2 _ td).1

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


