import IU13BMountNearDuoSheetReaderCollapsePlay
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
def SupportRead (M : ZFCModel.{0}) (P Ω δ C τ j L ρ η : M.obj) :=
  M.isTrans P ∧ M.mem Ω P ∧ M.mem δ P ∧ M.mem C P ∧ M.mem τ P ∧ M.mem j P ∧
    M.mem L P ∧ M.mem ρ P ∧ M.mem η P ∧
    Encloses M P Ω ρ L ∧ AgreementTests M P δ C τ j L ρ η

theorem code_support (_ok : DefaultEmpty M) (P Ω δ C τ j L ρ η : Nat) :
    CodeWith M (fun s => SupportRead M (s P) (s Ω) (s δ) (s C) (s τ) (s j) (s L) (s ρ) (s η)) := by
  obtain ⟨φ,law⟩ := Scope.ciAnd (encloses_code 0 6 5) (agreementTests_code 1 2 3 4 5 6 7)
  let r := push Ω (push δ (push C (push τ (push j (push L (push ρ (fun _ => η)))))))
  have sat := from_formula (code_class_sat M φ P r)
  have a : CodeWith M (fun s => M.isTrans (s P) ∧ M.mem (s Ω) (s P) ∧ M.mem (s δ) (s P) ∧
    M.mem (s C) (s P) ∧ M.mem (s τ) (s P) ∧ M.mem (s j) (s P) ∧ M.mem (s L) (s P) ∧
    M.mem (s ρ) (s P) ∧ M.mem (s η) (s P)) := by playcode _ok
  apply (a.both sat).congr
  intro s
  have cv (h : M.isTrans (s P) ∧ M.mem (s Ω) (s P) ∧ M.mem (s δ) (s P) ∧
      M.mem (s C) (s P) ∧ M.mem (s τ) (s P) ∧ M.mem (s j) (s P) ∧ M.mem (s L) (s P) ∧
      M.mem (s ρ) (s P) ∧ M.mem (s η) (s P)) :=
    law M (s P) h.1 (s ∘ r) (by
      obtain ⟨_,o,d,c,t,e,l,b,u⟩ := h
      rintro (_|_|_|_|_|_|_|i)
      exact o
      exact d
      exact c
      exact t
      exact e
      exact l
      exact b
      exact u)
  constructor
  · rintro ⟨h,v⟩
    have g := (cv h).mp v
    obtain ⟨tr,o,d,c,t,e,l,b,u⟩ := h
    exact ⟨tr,o,d,c,t,e,l,b,u,g⟩
  rintro ⟨tr,o,d,c,t,e,l,b,u,g⟩
  exact ⟨⟨tr,o,d,c,t,e,l,b,u⟩,(cv ⟨tr,o,d,c,t,e,l,b,u⟩).mpr g⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
