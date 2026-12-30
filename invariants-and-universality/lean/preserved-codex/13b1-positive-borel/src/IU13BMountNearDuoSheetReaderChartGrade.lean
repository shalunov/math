import IU13BMountNearDuoSheetReaderRegularRange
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

def Grade (M : ZFCModel.{0}) (P w δ b : M.obj) :=
  M.Ordinal b ∧ M.mem δ b ∧ (∀ a, M.mem a b → ∃ t, M.mem t b ∧ M.mem a t) ∧
    ∀ f, M.mem f P → M.Map f w b →
      ∃ x, M.mem x b ∧ ∀ i, M.mem i w → ∀ y, M.mem y b → M.atPair f i y → M.mem y x

theorem ci_grade (w d b : Nat) :
    Scope.codesIn (fun M P q => Grade M P (q w) (q d) (q b)) :=
  ciAnd (ordinal_code b) (ciAnd (ciMem d b) (ciAnd (ciBall b (ciBex (b+1) (ciMem 1 0)))
    (ciAll (ciImp (ciMap 0 (w+1) (b+1)) (ciBex (b+1) (ciBall (w+2)
      (ciBall (b+3) (ciImp (ciEntry 3 1 0) (ciMem 0 2)))))))))

theorem grade_regular (cf : M.Cofinality b b) (wd : M.mem M.omega δ) (db : M.mem δ b) :
    Grade M P M.omega δ b := by
  have o := cf.1.1
  have wb := o.1 _ db _ wd
  refine ⟨o,db,fun a ab => ⟨M.succ a,regular_limit cf wb a ab,at_top _ _⟩,?_⟩
  intro g _ m
  by_contra no
  apply cf.2.2 _ wb
  refine ⟨g,m,?_⟩
  intro x xb
  by_contra bad
  apply no
  refine ⟨x,xb,?_⟩
  intro i iw y yb a
  rcases o.2.2 x y xb yb with e|lt|lt
  · exact (bad ⟨i,iw,.inl (e.trans (map_at m a).symm)⟩).elim
  · exact (bad ⟨i,iw,.inr (by rw [map_at m a]; exact lt)⟩).elim
  exact lt

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
