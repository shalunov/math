import IU13BMountNearDuoSheetReaderLandedLow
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
structure Tabled (e₁ : Equipped a₁ Tree Subtype High Cap) (f T B j : M.obj)
    (r₃ : Loom.GStarRound M) : Prop where
  saved : M.atPair T j (Loom.packet r₃)
  date : M.mem r₃.n M.omega
  index : M.mem r₃.l M.omega
  arity : M.mem r₃.k M.omega
  word : M.Map r₃.t r₃.k M.omega
  segment : M.Map r₃.s r₃.k M.two
  bit : M.mem r₃.x M.two
  lower : M.mem r₃.w B
  cert : ImageCert e₁ f r₃.k r₃.w

def Journal (p₀ : Policy e₁ Clock νH) (f h₀ n i : M.obj) :=
  ∀ j, M.mem j n → ∃ r : Loom.GStarRound M,
    Tabled e₁ f (M.app (M.app f p₀.book.Tape) h₀) (M.app (M.app f W) i) j r

def Retains (p₀ : Policy e₁ Clock νH) (f h g h₀ y n i : M.obj) :=
  ∀ j, M.mem j n → ∀ r : Loom.GStarRound M,
    Tabled e₁ f (M.app (M.app f p₀.book.Tape) h₀) (M.app (M.app f W) i) j r →
    M.app g r.w = r.w ∧ M.atPair (M.app (M.app h p₀.book.Tape) y) j (Loom.packet (shiftOld M g r))

structure Passage (p₀ : Policy e₁ Clock νH) (I₀ E₀ d u R Z X P f h g h₀ : M.obj)
    (r₁ : Loom.GStarRound M) (i : M.obj) : Prop where
  now : Sitting p₀ I₀ E₀ d u R Z X f h₀ r₁ i
  next : StageLevel p₀ I₀ E₀ d u R Z P h
  step : Elementary M X P g
  comp : ∀ b, M.mem b Z → M.app h b = M.app g (M.app f b)
  fixes : ∀ b, M.mem b (M.app (M.app f W) i) → M.app g b = b

variable (way : Passage p₀ I₀ E₀ d u R Z X P f h g h₀ r₁ i)
include way

theorem Passage.bottom (small : M.mem a (M.app W d)) : M.app g a = a := by
  have cut := way.now.stage.cut
  have eq := way.comp a (cut.rank _ small)
  rw [cut.fixed _ small,way.next.cut.fixed _ small] at eq
  exact eq.symm

theorem Passage.natural (small : M.mem a M.omega) : M.app g a = a := by
  have cut := way.now.stage.cut
  exact way.bottom (a₁.stages.ordinals a₁.inc.1.1 (below_top cut.below) _
    (cut.strong.1.1.1 _ cut.strong.2.1 _ small))

theorem Passage.shape (entry : Tabled e₁ f T (M.app (M.app f W) i) j r₃) :
    moved M g r₃ = shiftOld M g r₃ := by
  obtain ⟨td,sd⟩ := digits_low way.now.stage.cut entry.arity entry.word entry.segment
  have tw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)
  unfold moved shiftOld
  rw [way.natural entry.date,way.natural entry.index,way.natural entry.arity,
    way.bottom td,way.fixes _ entry.lower,way.natural (M.omega_ord.1 _ tw _ entry.bit),way.bottom sd]

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
