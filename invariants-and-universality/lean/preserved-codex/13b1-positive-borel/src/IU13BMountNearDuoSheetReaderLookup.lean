import IU13BMountNearDuoSheetReaderHistory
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
variable {r₂ : Loom.GStarRound M}

theorem tape_at (el : Elementary M U P f) (tr : M.isTrans U) (tp : M.isTrans P)
    (o : Data p₀ I₀ E₀ U) (tape : M.mem p₀.book.Tape U)
    (hist : M.mem y (M.app f p₀.book.H))
    (jn : M.mem j (M.app (M.app f p₀.book.Length) y))
    (entry : M.atPair (M.app (M.app f p₀.book.Tape) y) j (Loom.packet r₂)) :
    Val M (M.app (M.app f p₀.book.Lens) y) j r₂.k ∧
    Val M (M.app (M.app f p₀.book.Words) y) j r₂.t ∧
    Val M (M.app (M.app f p₀.book.Subtypes) y) j r₂.w ∧
    Val M (M.app (M.app f p₀.book.Inputs) y) j r₂.x ∧
    (M.app (M.app f p₀.book.Length) y = M.succ j → M.app (M.app f p₀.book.Prev) y = r₂.u) := by
  have law := lift_agrees el tr tp o.d18 o.d12 tape o.d13 o.d14 o.d15 o.d16 o.d17 (history_table tr o tape)
  obtain ⟨n,_,A,ta,V,_,L,_,W,_,S,_,X,_,len,rec₀,prev,lens,words,subs,inputs,test⟩ := law _ hist
  rw [len.read] at jn ⊢
  rw [rec₀.read] at entry
  rw [prev.read,lens.read,words.read,subs.read,inputs.read]
  have z := (cell tp ta entry).2
  obtain ⟨i,z₁⟩ := ordered_parts tp z
  obtain ⟨l,z₂⟩ := ordered_parts tp z₁
  obtain ⟨k,z₃⟩ := ordered_parts tp z₂
  obtain ⟨t,z₄⟩ := ordered_parts tp z₃
  obtain ⟨u,z₅⟩ := ordered_parts tp z₄
  obtain ⟨w,z₆⟩ := ordered_parts tp z₅
  obtain ⟨x,s⟩ := ordered_parts tp z₆
  exact test _ jn _ z entry _ i _ l _ k _ t _ u _ w _ x _ s rfl
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
