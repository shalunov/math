import IU13BMountNearDuoSheetReaderInspect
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

def Past (M : ZFCModel.{0}) (Tape n B : M.obj) :=
  ∀ i, M.mem i n → ∃ r : Loom.GStarRound M, M.atPair Tape i (Loom.packet r) ∧ M.mem r.w B

theorem Past.known (turn : Turn p₀ h₀ r₁)
    (past : Past M (M.app p₀.book.Tape h₀) r₁.n B)
    (hi : M.mem i r₁.n) (slot : Stored p₀ h₀ i r₃) : M.mem r₃.w B := by
  obtain ⟨r,row,low⟩ := past _ hi
  rwa [slot.unique turn row]

theorem Past.none : Past M T M.empty B :=
  fun _ e => (M.laws.empty_spec _ e).elim

def shiftOld (M : ZFCModel.{0}) (f : M.obj) (r : Loom.GStarRound M) : Loom.GStarRound M :=
  {r with u := M.app f r.u}

theorem retained_cell (m : AtCut e₁ d r₁.u R Z P f)
    (wx : M.mem W Z) (turn : Turn p₀ h₀ r₁) (tape : M.mem p₀.book.Tape Z)
    (step : Continued p₀ I₀ E₀ h₀ r₁ f P w flag want b y r₂)
    (past : Past M (M.app p₀.book.Tape h₀) r₁.n (M.app W d))
    (hi : M.mem i r₁.n) (slot : Stored p₀ h₀ i r₃) :
    M.atPair (M.app (M.app f p₀.book.Tape) y) i (Loom.packet (shiftOld M f r₃)) ∧
    M.mem r₃.w (M.app f (M.app W d)) := by
  have low := past.known turn hi slot
  have eq := m.fixed _ low
  have iw := M.omega_ord.1 _ turn.legal.1 _ hi
  have old := inherited m turn tape step iw slot.saved
  rw [slot.shape m] at old
  unfold remap at old
  rw [eq] at old
  refine ⟨old,?_⟩
  have vx := (cell m.source wx (a₁.stages.1.choose_spec.2 _ (below_top m.below)).2).2
  have mem := (m.arrow.mem_iff (m.rank _ low) vx).mpr low
  rwa [eq] at mem
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
