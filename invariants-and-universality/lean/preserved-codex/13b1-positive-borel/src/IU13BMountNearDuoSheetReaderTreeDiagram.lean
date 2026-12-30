import IU13BMountNearDuoSheetReaderArrowBank
import IU13BMountNearDuoSheetReaderNetworkTree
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

structure FullOrder (M : ZFCModel.{0}) (L O J T A F : M.obj) : Prop where
  tree : OriginalTreeDiagram M L T A F
  strict : ∀ i j, M.atPair T i j ↔ M.mem i j ∧ ∃ f, Line M L O J i j f
  index : ∀ i j f, StageArrow M A i j f ↔ Line M L O J i j f
  trans : ∀ i j k, M.atPair T i j → M.atPair T j k → M.atPair T i k

theorem Grove.generate (tree : Grove M L O J) : ∃ T A F, FullOrder M L O J T A F := by
  obtain ⟨T,t⟩ := tree.order
  obtain ⟨A,F,idx,bound⟩ := tree.arrows
  have tr (i j k) (e : M.atPair T i j) (h : M.atPair T j k) : M.atPair T i k := by
    obtain ⟨ij,f,a⟩ := (t _ _).mp e
    obtain ⟨jk,g,b⟩ := (t _ _).mp h
    obtain ⟨c,line,_⟩ := tree.closes _ b.target i j f g a b
    exact (t _ _).mpr ⟨M.omega_ord.2.1 _ b.target _ jk _ ij,_,line⟩
  refine ⟨T,A,F,⟨tree.trans,?_,?_,?_,?_,bound⟩,t,idx,tr⟩
  · intro i j iw _ step
    rcases step with rfl|edge
    · obtain ⟨f,id⟩ := ident M (M.app L _)
      exact ⟨_,(idx _ _ _).mpr (Line.self L O J iw id)⟩
    obtain ⟨f,line⟩ := ((t _ _).mp edge).2
    exact ⟨f,(idx _ _ _).mpr line⟩
  · intro i j f _ jw _ h
    exact (tree.sound j jw i f ((idx _ _ _).mp h)).1
  · intro i j f g a b
    have l := (idx _ _ _).mp a
    exact (tree.sound j l.target i f l).2 g ((idx _ _ _).mp b)
  intro i j k f g h _ _ kw _ _ a b c x xx
  obtain ⟨q,line,ev⟩ := tree.closes k kw i j f g ((idx _ _ _).mp a) ((idx _ _ _).mp b)
  rw [(tree.sound _ kw _ _ ((idx _ _ _).mp c)).2 q line]
  exact ev x xx
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

