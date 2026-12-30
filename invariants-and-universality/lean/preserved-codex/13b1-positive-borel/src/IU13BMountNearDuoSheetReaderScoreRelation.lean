import IU13BMountNearDuoSheetReaderShiftedMoves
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

def Ends (M : ZFCModel.{0}) (D E : M.obj) : Prop :=
  ∀ B, M.sub B D → (∃ x, M.mem x B) →
    ∃ x, M.mem x B ∧ ∀ y, M.mem y B → ¬ M.atPair E x y

theorem scores_relation (scores : M.Map r D α) :
    ∃ E, M.Rel D D E (fun t u => M.mem (M.app r u) (M.app r t)) ∧ Ends M D E := by
  obtain ⟨E,h⟩ := M.relate D D (M.env r)
    (fun s => ∃ a b, M.atPair (s 2) (s 1) a ∧ M.atPair (s 2) (s 0) b ∧ M.mem a b)
    (by sets16410)
  change M.Rel D D E (fun t u => ∃ a b, M.atPair r u a ∧ M.atPair r t b ∧ M.mem a b) at h
  have ed : M.Rel D D E (fun t u => M.mem (M.app r u) (M.app r t)) := by
    refine ⟨h.1,fun t u td ud => (h.2 _ _ td ud).trans ⟨?_,?_⟩⟩
    · rintro ⟨a,b,ua,tb,ab⟩
      rwa [map_at scores ua,map_at scores tb]
    exact fun q => ⟨_,_,(scores.2 _ ud).2,(scores.2 _ td).2,q⟩
  refine ⟨E,ed,?_⟩
  rintro A sub ⟨x,xa⟩
  obtain ⟨B,q⟩ := M.cut α (push A (M.env r))
    (fun v => ∃ j, M.mem j (v 1) ∧ M.atPair (v 2) j (v 0)) (by sets16410)
  change ∀ b, M.mem b B ↔ M.mem b α ∧ ∃ j, M.mem j A ∧ M.atPair r j b at q
  have t := scores.2 _ (sub _ xa)
  obtain ⟨u,ub,min⟩ := M.laws.foundation _ (nonempty_set ((q _).mpr ⟨t.1,_,xa,t.2⟩))
  obtain ⟨_,j,ja,rj⟩ := (q _).mp ub
  refine ⟨_,ja,?_⟩
  intro k ka jk
  have ab : M.mem (M.app r k) (M.app r j) := (ed.2 _ _ (sub _ ja) (sub _ ka)).mp jk
  rw [map_at scores rj] at ab
  have b := scores.2 _ (sub _ ka)
  exact min _ ab ((q _).mpr ⟨b.1,_,ka,b.2⟩)

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
