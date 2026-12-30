import IU13BMountNearDuoSheetReaderHullStages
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
variable (c₁ : Counted M X A B f)
include c₁

theorem Counted.drop (la : M.mem L A) (ja : M.mem J A) (ya : M.mem Y A) (ra : M.mem R A)
    (lm : M.Map L M.omega Y) (rm : M.Map R M.omega D)
    (orig : OriginalTreeDiagram M L O J F)
    (dates : ∀ i j, M.atPair O i j → M.mem i M.omega ∧ M.mem j M.omega)
    (drop : Current.EvenDrop M L O J I R) :
    Current.EvenDrop M (M.app f L) O (M.app f J) I (M.app f R) := by
  have room i (iw : M.mem i M.omega) := c₁.value la (c₁.cut.hull.digits _ iw) lm iw
  have atR i (iw : M.mem i M.omega) (ev : ¬M.mem i I) :
      M.mem (M.app R i) (M.app L i) := by
    obtain ⟨x,h,e⟩ := drop.1 _ iw ev
    rwa [map_at rm e]
  constructor
  · intro i iw ev
    have ia := c₁.cut.hull.digits _ iw
    have va := c₁.value ra ia rm iw
    have p := (c₁.cut.graph_entry ra ia va).mpr (rm.2 _ iw).2
    rw [c₁.cut.digit iw] at p
    rw [c₁.nth la ya lm iw]
    exact ⟨_,(c₁.mem va (room _ iw)).mpr (atR i iw ev),p⟩
  intro i j g x y a b o h r t
  obtain ⟨iw,jw⟩ := dates _ _ o
  obtain ⟨w,wa,z,rfl⟩ := c₁.preimage_at ja iw jw h
  obtain ⟨x,xa,rx,rfl⟩ := c₁.row ra iw r
  obtain ⟨y,y₀,ry,rfl⟩ := c₁.row ra jw t
  have m := (orig.admissible _ _ _ iw jw (.inr o) z).1
  have xi : M.mem x (M.app L i) := (map_at rm rx) ▸ atR _ iw a
  rw [c₁.eval wa (room _ iw) (room _ jw) m xa xi]
  exact (c₁.mem y₀ (c₁.value wa xa m xi)).mpr (drop.2 _ _ _ _ _ a b o z rx ry)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

