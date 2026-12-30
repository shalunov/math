import IU13BMountNearDuoSheetReaderTermWith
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
variable {a' b' : (Nat → M.obj) → M.obj}
variable {c' : (Nat → M.obj) → M.obj}

theorem TermWith.rel3 (a : TermWith M a') (b : TermWith M b') (c : TermWith M c')
    (rel : M.obj → M.obj → M.obj → Prop)
    (test : ∀ i j k : Nat, M.D (fun s => rel (s i) (s j) (s k))) :
    CodeWith M (fun s => rel (a' s) (b' s) (c' s)) := by
  apply a.bind (fun s x => rel x (b' s) (c' s))
  apply (b.shift Nat.succ).bind (fun s y => rel (s 0) y (c' (fun i => s (i+1))))
  exact (c.shift (fun i => i+2)).bind (fun s z => rel (s 1) (s 0) z) (from_formula (test 2 1 0))

theorem TermWith.graph (a : TermWith M a') (b : TermWith M b') (c : TermWith M c') :
    CodeWith M (fun s => M.Map (a' s) (b' s) (c' s)) := a.rel3 b c M.Map (D.graph M)

theorem TermWith.atPair (a : TermWith M a') (b : TermWith M b') (c : TermWith M c') :
    CodeWith M (fun s => M.atPair (a' s) (b' s) (c' s)) := (b.ordered c).mem a

theorem TermWith.sub (a : TermWith M a') (b : TermWith M b') :
    CodeWith M (fun s => M.sub (a' s) (b' s)) := a.relation b M.sub (D.sub M)

theorem TermWith.trans (a : TermWith M a') : CodeWith M (fun s => M.isTrans (a' s)) := by
  apply a.bind (fun _ x => M.isTrans x)
  apply from_formula
  unfold Sets.isTrans
  sets16410

theorem TermWith.ordinal (a : TermWith M a') : CodeWith M (fun s => M.Ordinal (a' s)) := by
  apply a.bind (fun _ x => M.Ordinal x)
  apply from_formula
  unfold Sets.Ordinal Sets.isTrans
  sets16410

theorem TermWith.weaken (a : TermWith M a') :
    TermWith M (fun s => a' (fun i => s (i+1))) := a.shift Nat.succ
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

