import IU13BMountNearDuoSheetReaderRegularFall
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

def ReadsRanks (M : ZFCModel.{0}) (X b F : M.obj) :=
  ∀ i, M.mem i X → (M.mem i b ∨ i = b) →
    (∃ U, M.mem U X ∧ M.atPair F i U) ∧
    ∀ U, M.mem U X → M.atPair F i U → ∀ z, M.mem z X →
      (M.mem z U ↔ ∃ t, M.mem t i ∧ ∃ B, M.mem B X ∧ M.atPair F t B ∧ M.sub z B)

theorem ci_reads_ranks : Scope.codesIn (fun M P r => ReadsRanks M P (r 0) (r 1)) :=
  ciAll (ciImp (ciOr (ciMem 0 1) (ciEq 0 1))
    (ciAnd (ciSome (ciEntry 3 1 0))
      (ciAll (ciImp (ciEntry 3 1 0) (ciAll (ciIff (ciMem 0 1)
        (ciBex 2 (ciSome (ciAnd (ciEntry 6 1 0) (ciSub 2 0))))))))))

theorem reads_history (tx : M.isTrans X) (o : M.Ordinal b) (bx : M.mem b X) (fx : M.mem F X) :
    ReadsRanks M X b F ↔ History M X b F := by
  have all i z (p : M.atPair F i z) := (ordered_parts tx (tx _ fx _ p)).2
  constructor
  · intro s
    refine ⟨tx,o,bx,fx,?_⟩
    intro i ih
    have j := (M.mem_succ _ _).mp ih
    obtain ⟨⟨u,_,a⟩,h⟩ := s _ (j.elim (tx _ bx _) (fun e => e.symm ▸ bx)) j
    refine ⟨⟨_,a⟩,?_⟩
    intro v iv z zx
    rw [h _ (all _ _ iv) iv _ zx]
    exact ⟨fun ⟨t,ti,B,_,tb,sub⟩ => ⟨_,ti,_,tb,sub⟩,
      fun ⟨t,ti,B,tb,sub⟩ => ⟨_,ti,_,all _ _ tb,tb,sub⟩⟩
  intro h i _ j
  obtain ⟨⟨u,a⟩,k⟩ := h.level _ ((M.mem_succ _ _).mpr j)
  refine ⟨⟨_,all _ _ a,a⟩,?_⟩
  intro v _ iv z zx
  rw [k _ iv _ zx]
  exact ⟨fun ⟨t,ti,B,tb,sub⟩ => ⟨_,ti,_,all _ _ tb,tb,sub⟩,
    fun ⟨t,ti,B,_,tb,sub⟩ => ⟨_,ti,_,tb,sub⟩⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


