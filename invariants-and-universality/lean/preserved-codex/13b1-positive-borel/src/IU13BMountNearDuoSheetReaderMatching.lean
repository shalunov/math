import IU13BMountNearDuoSheetReaderPairedLabels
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
variable {root : M.obj}

theorem LiftedWord.matching
    (word : LiftedWord p₀ I₀ E₀ Γ Catalog Table d u R μ V P h i r₁ A)
    (names : ExactNames e₁) (wood : Woodin M δ) (sv : RuleSeven e₁)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (rt : M.atPair a₁.marks (M.ordered M.empty M.empty) root)
    (stable : Stable a₁) (rank : AllRanks e₁ L E₀)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH)
    (now : Guarded p₀ I₀ E₀ E U T Z X F h₀ r₁ i) :
    ∃ x, Shorter e₁ r₁.k r₁.u i x ∧ Entered e₁ h i r₁.k x ∧
      Joined e₁ h Catalog Table Γ νH r₁.k r₁.s r₁.t A r₁.u i x := by
  obtain ⟨stage,_,data,ent,_,reach⟩ := word
  have k := stage.kit
  have m := stage.cut
  obtain ⟨_,kw,tm,_,_,_,_,sm,_⟩ := now.move.legal
  have bit : (shiftedAtoms e₁ F).X = M.two := by
    change M.app F e₁.atoms.X = _
    rw [e₁.bx]
    exact (now.stage.cut.nat (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1))).2
  rw [bit] at sm
  obtain ⟨_,mt,_⟩ := (e₁.auth _ _ _).mp now.book.node
  obtain ⟨_,prov⟩ := data.prov
  unfold roomData at prov
  obtain ⟨_,hx,law⟩ := permits_in_odd m k.stock data.gx k.under prov wood sv p₀.guard.gap
    p₀.guard.bound tree empty kw sm tm rt mt data.cat
  obtain ⟨c,pr,keyed⟩ := now.program_hit wood stable rank
  obtain ⟨hh,high,_⟩ := data.unpack m.source
  have paid := charged_odd stable m k.stock data.gx k.under hh high pr gap kw tree mt data.tbl
  exact paired_labels names wood sv agree present kw now.book.below rt mt stage.returns
    k.stock data.gx hx law paid keyed ent reach
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

