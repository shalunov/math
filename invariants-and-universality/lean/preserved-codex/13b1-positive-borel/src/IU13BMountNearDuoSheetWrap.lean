import IU13BMountNearDuoSheetMarks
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
def wrap (p₀ : Policy e₁ Clock νH) (u R U : M.obj) :=
  M.ordered e₁.atoms.types (M.ordered e₁.atoms.domain (M.ordered e₁.atoms.arity (M.ordered e₁.payload (M.ordered e₁.atoms.high (M.ordered e₁.atoms.cap (M.ordered e₁.atoms.subtype (M.ordered a₁.marks (M.ordered (M.power a₁.codes) (M.ordered p₀.filter (M.ordered u (M.ordered R (U))))))))))))

theorem unpack (p₀ : Policy e₁ Clock νH)
    (r0 : M.mem (wrap p₀ u R U) Z) (tx : M.isTrans Z) (tp : M.isTrans P)
    (el : Elementary M Z P f) (dd : M.mem d δ) (reg : Inaccessible M d) (rk : M.sub (M.app W d) Z)
    (fixed : ∀ x, M.mem x (M.app W d) → M.app f x = x) :
    M.mem U Z ∧ M.mem p₀.filter Z ∧ M.mem a₁.marks Z ∧ M.mem (M.power a₁.codes) Z ∧
      AtCut e₁ d u R Z P f := by
  unfold wrap at r0
  obtain ⟨v0,r1⟩ := ordered_parts tx r0
  obtain ⟨v1,r2⟩ := ordered_parts tx r1
  obtain ⟨v2,r3⟩ := ordered_parts tx r2
  obtain ⟨v3,r4⟩ := ordered_parts tx r3
  obtain ⟨v4,r5⟩ := ordered_parts tx r4
  obtain ⟨v5,r6⟩ := ordered_parts tx r5
  obtain ⟨v6,r7⟩ := ordered_parts tx r6
  obtain ⟨v7,r8⟩ := ordered_parts tx r7
  obtain ⟨v8,r9⟩ := ordered_parts tx r8
  obtain ⟨v9,r10⟩ := ordered_parts tx r9
  obtain ⟨v10,r11⟩ := ordered_parts tx r10
  obtain ⟨v11,r12⟩ := ordered_parts tx r11
  exact ⟨r12,v9,v7,v8,el,tx,tp,dd,reg,rk,fixed,v11,v10,v0,v1,v2,v3,v4,v5,v6⟩
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
