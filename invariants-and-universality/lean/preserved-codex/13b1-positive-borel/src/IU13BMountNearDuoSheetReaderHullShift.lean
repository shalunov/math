import IU13BMountNearDuoSheetReaderHullMarks
import IU13BMountNearDuoSheetReaderHullLinked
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
open IU13B2.Dyadic
variable {φ ψ : M.obj → Prop} {ℓ : List Formula} {env : Nat → M.obj}

variable {Q₀ X₀ Z₀ : M.obj}

variable {π : M.obj}

def ShiftedEdges (M : ZFCModel.{0}) (δ L T J A f : M.obj) :=
  ∀ i j g τ, M.mem i M.omega → M.mem j M.omega → M.atPair T i j →
    StageArrow M J i j g → Jumps M δ (M.app L i) g τ →
    M.mem τ A ∧ StageArrow M (M.app f J) i j (M.app f g) ∧
      Jumps M (M.app f δ) (M.app (M.app f L) i) (M.app f g) (M.app f τ)

theorem Reduced.shifted (pack : Reduced M L T J F Y R I X A B f π)
    (od : M.Ordinal δ) (da : M.mem δ A) (ka : M.mem K A) (index : ShiftIndex M F δ K)
    (lm : M.Map L M.omega Y) (orig : OriginalTreeDiagram M L T J F) :
    ShiftedEdges M δ L T J A f := by
  intro i j g τ iw jw e h jumps
  obtain ⟨w,td,ti,jump,fix⟩ := jumps
  have m := (orig.admissible _ _ _ iw jw (.inr e) h).1
  obtain ⟨ga,gh,_⟩ := pack.transfer _ _ _ iw jw h
  have c := pack.frame
  have tr := orig.ranks _ iw
  have ta := c.mark ka ga index od (orig.bound _ _ _ h) m tr ti td jump fix
  have ia := c.value pack.models (c.cut.hull.digits _ iw) lm iw
  have ja := c.value pack.models (c.cut.hull.digits _ jw) lm jw
  have low := (c.mem c.cut.hull.nat ta).mpr w
  rw [c.cut.omega] at low
  unfold Jumps
  rw [pack.triangle _ iw]
  exact ⟨ta,gh,low,(c.mem ta da).mpr td,(c.mem ta ia).mpr ti,c.moves ga ia ja m ta ti tr jump fix⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

