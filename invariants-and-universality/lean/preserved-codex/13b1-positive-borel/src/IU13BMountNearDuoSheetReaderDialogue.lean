import IU13BMountNearDuoSheetReaderBits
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

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d Z u τ₀ w₀ D K left right)

def Dialogue (M : ZFCModel.{0}) (Clock K D left right z r : M.obj) :=
  ∃ U p, LoggedRun M Clock K D left right z U ∧ Bits M U p ∧ Current.Read M Clock p z r

theorem code_dialogue (ok : DefaultEmpty M) (Clock K D left right : M.obj) (z r : Nat) :
    CodeWith M (fun s => Dialogue M Clock K D left right (s z) (s r)) := by
  unfold Dialogue Bits Current.Read
  iterate 2 apply CodeWith.some
  apply CodeWith.both
  · exact code_run ok Clock K D left right (z+2) 1
  playcode ok

theorem odd_set (ok : DefaultEmpty M) (Clock p : M.obj) :
    ∃ r, M.mem r (M.power M.omega) ∧ ∀ i, M.mem i M.omega →
      (M.app p (M.succ (M.app Clock i)) = M.one ↔ M.mem i r) := by
  have code : CodeWith M (fun s => M.app p (M.succ (M.app Clock (s 0))) = M.one) := by
    playcode ok
  obtain ⟨r,eq⟩ := code.cut (M.env M.empty) M.omega
  exact ⟨r,(M.laws.power_spec _ _).mpr fun i h => ((eq i).mp h).1,
    fun i iw => ⟨fun h => (eq i).mpr ⟨iw,h⟩, fun h => ((eq i).mp h).2⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

