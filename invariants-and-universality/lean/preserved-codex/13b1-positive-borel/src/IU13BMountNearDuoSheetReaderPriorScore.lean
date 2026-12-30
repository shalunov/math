import IU13BMountNearDuoSheetReaderRelayReact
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

theorem composite_read {a A B D : M.obj}
    (m₀ : AtCut e₁ d u R Z X f) (m₁ : AtCut e₁ d u R Z P h)
    (comp : ∀ b, M.mem b Z → M.app h b = M.app g (M.app f b))
    (step : Elementary M X P g)
    (az : M.mem A Z) (bz : M.mem B Z) (dz : M.mem D Z)
    (map : M.Map D A B) (aa : M.mem a (M.app f A)) :
    M.app h D = M.app g (M.app f D) ∧
      M.app (M.app h D) (M.app g a) = M.app g (M.app (M.app f D) a) := by
  have low := image_map m₀.arrow m₀.source m₀.target az bz dz map
  have high := image_map m₁.arrow m₁.source m₁.target az bz dz map
  have up := image_entry step m₀.target m₁.target (m₀.arrow.1.2 _ dz).1 (low.2 _ aa).2
  rw [←comp _ dz] at up
  exact ⟨comp _ dz,map_at high up⟩

theorem prior_score (m₀ : AtCut e₁ d u R Z X f) (m₁ : AtCut e₁ d u R Z P h)
    (comp : ∀ b, M.mem b Z → M.app h b = M.app g (M.app f b))
    (step : Elementary M X P g)
    (o : Data p₀ I₀ E₀ Z) (rows : PolicyRows p₀ Z)

    (lm : M.mem p₀.labels Z) (now : ImageTurn p₀ I₀ E₀ f h₀ r₁)
    (pref : Preferred p₀ I₀ E₀) :
    M.app (M.app h p₀.score) (ready M (M.app g h₀)) =
      M.app g (M.app (M.app f p₀.score) (ready M h₀)) := by
  have sub := (transport_local (Scope.ciSub 0 1)
    m₀.arrow m₀.source m₀.target 1 (fun _ => I₀) rows.reach (fun _ _ => o.d19)).mp pref.sub
  have act := sub _ now.active
  have old := (composite_read m₀ m₁ comp step rows.reach lm o.d22
    p₀.scheme.policies.ranked.2.2.1.map act).2
  have hx : M.mem (M.ordered M.empty h₀) X := m₀.target _ (m₀.arrow.1.2 _ rows.reach).1 _ act
  have fix := comp _ o.d0
  rw [(m₀.nat M.laws.infinity.1.1).2,(m₁.nat M.laws.infinity.1.1).2] at fix
  change M.app _ (M.app g (M.ordered M.empty h₀)) = _ at old
  rw [image_ordered step m₀.target m₁.target hx,←fix] at old
  exact old

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
