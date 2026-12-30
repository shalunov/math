import IU13BMountNearDuoSheetReaderPast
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
variable {r₂ r₃ : Loom.GStarRound M}

def Keeps (M : ZFCModel.{0}) (Old New n f : M.obj) :=
  ∀ i, M.mem i n → ∀ r : Loom.GStarRound M, M.atPair Old i (Loom.packet r) →
    M.app f r.w = r.w ∧ M.atPair New i (Loom.packet (shiftOld M f r))

theorem past_step (m : AtCut e₁ d r₁.u R Z P f) (wx : M.mem W Z)
    (turn : Turn p₀ h₀ r₁) (tape : M.mem p₀.book.Tape Z)
    (step : Continued p₀ I₀ E₀ h₀ r₁ f P w flag want b y r₂)
    (past : Past M (M.app p₀.book.Tape h₀) r₁.n (M.app W d))
    (hit : M.mem w (M.app f (M.app W d))) :
    Keeps M (M.app p₀.book.Tape h₀) (M.app (M.app f p₀.book.Tape) y) r₁.n f ∧
    Past M (M.app (M.app f p₀.book.Tape) y) r₂.n (M.app f (M.app W d)) := by
  constructor
  · intro i hi r row
    obtain ⟨r₀,slot⟩ := old_cell turn hi
    obtain rfl := slot.unique turn row
    exact ⟨m.fixed _ (past.known turn hi slot),(retained_cell m wx turn tape step past hi slot).1⟩
  intro i hi
  rw [step.date] at hi
  rcases (M.mem_succ _ _).mp hi with old|rfl
  · obtain ⟨r,slot⟩ := old_cell turn old
    exact ⟨shiftOld M f r,retained_cell m wx turn tape step past old slot⟩
  exact ⟨NativeGstar.withRaw (shiftAnswer M f r₁ w) b,step.prior.last,hit⟩

theorem Past.larger (past : Past M T n B) (inc : M.sub B D) : Past M T n D := by
  intro i hi
  obtain ⟨r,cell,small⟩ := past i hi
  exact ⟨r,cell,inc _ small⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
