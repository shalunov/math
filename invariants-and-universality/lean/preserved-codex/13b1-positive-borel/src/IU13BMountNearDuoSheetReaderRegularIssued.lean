import IU13BMountNearDuoSheetReaderSupported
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}
variable {π : M.obj}

theorem Supported.land (s : Supported M δ X P N g τ η)
    (stage : StageLevel p₀ I₀ E₀ d u R (M.app V μ) P f)
    (room : StageRoom M δ θ μ V P) (old : StageRoom M δ θ μ V X) :
    Issuance M δ X P (M.app f (M.app W δ)) N g τ η ∧
    ∃ ρ β C B Y j l t L, M.mem τ η ∧ M.mem η ρ ∧
      Mounted M δ X P τ ρ β C B Y j l t L N g ∧
      Encloses M P M.omega ρ L ∧ AgreementTests M P δ C τ j L ρ η ∧
      RelativeMap M C B Y j τ ρ L l t ∧
      Landed M X P C Y j τ ρ (M.app f (M.app W δ)) l t L N g := by
  obtain ⟨ρ,β,C,B,Y,j,l,t,L,te,er,m,_,_,rfl,rfl,_,_,_,_,_,_,_,_,_,encl,tests⟩ := s
  have h := m.identify stage room old
  exact ⟨⟨te,ρ,β,C,B,Y,j,l,t,L,er,m,h⟩,ρ,β,C,B,Y,j,l,t,L,te,er,m,encl,tests,h⟩

theorem Supported.critical {τ' : M.obj} (s : Supported M δ X P N g τ η)
    (stage : StageLevel p₀ I₀ E₀ d u R (M.app V μ) P f)
    (room : StageRoom M δ θ μ V P) (old : StageRoom M δ θ μ V X)
    (other : Jumps M δ X g τ') : τ' = τ := by
  have a := Issuance.jump a₁.inc.1.1 (s.land stage room old).1
  rcases a₁.inc.1.1.2.2 _ _ other.2.1 a.2.1 with h|h|h
  · exact h
  · exact (not_self M _ (a.2.2.2.2 _ h ▸ other.2.2.2.1)).elim
  exact (not_self M _ (other.2.2.2.2 _ h ▸ a.2.2.2.1)).elim

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


