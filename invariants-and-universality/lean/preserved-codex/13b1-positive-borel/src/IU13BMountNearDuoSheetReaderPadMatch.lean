import IU13BMountNearDuoSheetReaderPadBack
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

theorem pad_match (names : ExactNames e₁) (wood : Woodin M δ) (sv : RuleSeven e₁)
    (agree : AgreesAt M Worlds Γ a₁.codes Tower a₁.sats νL νH) (present : M.mem Tree Worlds)
    (tree : M.mem Tree (M.app Tower νL)) (empty : M.mem (Policies.blank M) Tree)
    (data : PadData e₁ Γ νH Catalog Table Z)
    (now : Guarded p₀ I₀ E₀ d u R Z X f h₀ r₁ i)
    (zero : r₁.k = M.empty)
    (stable : Stable a₁) (rank : AllRanks e₁ L E₀)
    (gap : M.mem (nativeRankFour M (M.succ (triple M νL))) νH) :
    ∃ x, Shorter e₁ r₁.k r₁.u i x ∧ Entered e₁ f i r₁.k x ∧
      Matched e₁ f Catalog Table Γ νH r₁.k r₁.s r₁.t M.empty r₁.u i x := by
  have k := now.stage.kit
  have m := now.stage.cut
  obtain ⟨x,cut,xe,back⟩ := pad_back names wood sv agree present tree empty data now zero
  obtain ⟨c,pr,keyed⟩ := now.program_hit wood stable rank
  obtain ⟨_,mark,_⟩ := (e₁.auth _ _ _).mp now.book.node
  obtain ⟨hh,high,_⟩ := data.unpack m.source
  have paid := charged_odd stable m k.stock data.gx k.under hh high pr gap
    now.move.legal.2.1 tree mark data.tbl
  have dd : M.mem i (M.app f δ) := by rw [now.stage.fix]; exact now.book.below
  exact ⟨x,cut,xe,match_rows paid back now.book.image xe dd cut (keyed _ cut)⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
