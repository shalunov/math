import IU13BMountNearDuoSheetReaderUniformBook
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
def Feed (M : ZFCModel.{0}) (Clock z n b : M.obj) :=
  M.mem b M.two ∧
    (b = M.one ↔ ∃ j, M.mem j M.omega ∧ n = M.app Clock j ∧ M.mem j z)

theorem feed (M : ZFCModel.{0}) (Clock z n : M.obj) : ∃ b, Feed M Clock z n b := by
  by_cases h : ∃ j, M.mem j M.omega ∧ n = M.app Clock j ∧ M.mem j z
  · exact ⟨M.one,(IU11121.Forcing.two_iff M.laws _).mpr (.inr rfl),iff_of_true rfl h⟩
  exact ⟨M.empty,(IU11121.Forcing.two_iff M.laws _).mpr (.inl rfl),
    iff_of_false (Ne.symm (IU11121.Forcing.one_ne M.laws)) h⟩

theorem bit_unique (bt : M.mem b M.two) (ct : M.mem c M.two) (eq : b = M.one ↔ c = M.one) :
    b = c := by
  rcases (IU11121.Forcing.two_iff M.laws _).mp bt with rfl|rfl
  · exact ((IU11121.Forcing.two_iff M.laws _).mp ct |>.resolve_right
      (fun e => IU11121.Forcing.one_ne M.laws (eq.mpr e).symm)).symm
  exact (eq.mp rfl).symm

theorem Feed.unique (a : Feed M Clock z n b) (c' : Feed M Clock z n c) :
    b = c := bit_unique a.1 c'.1 (a.2.trans c'.2.symm)

theorem code_feed (ok : DefaultEmpty M) (Clock : M.obj) (z n b : Nat) :
    CodeWith M (fun q => Feed M Clock (q z) (q n) (q b)) := by
  unfold Feed
  playcode ok
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

