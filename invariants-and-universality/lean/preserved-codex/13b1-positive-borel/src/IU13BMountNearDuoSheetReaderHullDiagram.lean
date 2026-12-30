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

theorem Counted.tree (la : M.mem L A) (ja : M.mem J A) (fa : M.mem F A) (ya : M.mem Y A)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (lm : M.Map L M.omega Y) (orig : OriginalTreeDiagram M L O J F) :
    OriginalTreeDiagram M (M.app f L) O (M.app f J) (M.app f F) := by
  have tr (i j k) (a : TreeStep M O i j) (b : TreeStep M O j k) : TreeStep M O i k := by
    rcases a with rfl|a
    · exact b
    rcases b with rfl|b
    · exact .inr a
    exact .inr (trans _ _ _ a b)
  have room i (iw : M.mem i M.omega) := c₁.value la (c₁.cut.hull.digits _ iw) lm iw
  have read i (iw : M.mem i M.omega) := c₁.nth la ya lm iw
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i iw
    rw [read _ iw]
    exact c₁.section_trans (room _ iw) (orig.ranks _ iw)
  · intro i k iw kw ik
    obtain ⟨_,h⟩ := orig.arrow _ _ iw kw ik
    exact ⟨_,(c₁.preserve_arrow ja iw kw orig h).2⟩
  · intro i k g iw kw ik h
    obtain ⟨_,ga,p,rfl⟩ := c₁.preimage_at ja iw kw h
    rw [read _ iw,read _ kw]
    exact c₁.arrow ga (room _ iw) (room _ kw) (orig.admissible _ _ _ iw kw ik p)
  · intro i k g h a b
    obtain ⟨u,v,w,ua,va,_,e,rfl,rfl,rfl⟩ := c₁.preimage ja a
    obtain ⟨u',v',w',u₀,v₀,_,e',i',k',rfl⟩ := c₁.preimage ja b
    obtain rfl := c₁.cut.injective _ _ u₀ ua i'
    obtain rfl := c₁.cut.injective _ _ v₀ va k'
    exact congrArg (M.app f) (orig.unique _ _ _ _ e e')
  · intro i k l g h q iw kw lw ik kl a b d x xi
    obtain ⟨g₀,ga,g₁,rfl⟩ := c₁.preimage_at ja iw kw a
    obtain ⟨h₀,ha,h₁,rfl⟩ := c₁.preimage_at ja kw lw b
    obtain ⟨q₀,qa,q₁,rfl⟩ := c₁.preimage_at ja iw lw d
    have gm := (orig.admissible _ _ _ iw kw ik g₁).1
    have hm := (orig.admissible _ _ _ kw lw kl h₁).1
    rw [read _ iw] at xi
    obtain ⟨y,y₀,yi,rfl⟩ := (c₁.cut.graph.image (room _ iw)).mp xi
    have qm : M.Map q₀ (M.app L i) (M.app L l) := by
      exact (orig.admissible _ _ _ iw lw (tr i k l ik kl) q₁).1
    rw [c₁.eval qa (room _ iw) (room _ lw) qm y₀ yi,
      c₁.eval ga (room _ iw) (room _ kw) gm y₀ yi,
      c₁.eval ha (room _ kw) (room _ lw) hm (c₁.value ga y₀ gm yi) (gm.2 _ yi).1,
      orig.cocycle _ _ _ _ _ _ iw kw lw ik kl g₁ h₁ q₁ _ yi]
  intro _ _ _ d
  obtain ⟨_,_,_,_,_,ga,h,_,_,rfl⟩ := c₁.preimage ja d
  exact (c₁.mem ga fa).mpr (orig.bound _ _ _ h)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

