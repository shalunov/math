import IU13BMountNearDuoSheetReaderCapturePair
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
variable {Q : M.obj → M.obj → Prop}
theorem CodeWith.rel (p : CodeWith M (fun s => Q (s 1) (s 0))) (A B : M.obj) :
    ∃ r, M.Rel A B r Q := by
  obtain ⟨C,hC⟩ := M.cartesian A B
  have test : CodeWith M (fun s => ∃ x y, s 0 = M.ordered x y ∧ Q x y) := by
    apply CodeWith.some
    apply CodeWith.some
    apply CodeWith.both _ p
    exact (param_var M 2).eq ((param_var M 1).ordered (param_var M 0))
  obtain ⟨R,h⟩ := test.cut (M.env M.empty) C
  refine ⟨R,fun _ m => (hC _).mp ((h _).mp m).1,?_⟩
  intro x y xa yb
  constructor
  · intro a
    obtain ⟨_,u,v,e,r⟩ := (h _).mp a
    obtain ⟨eu,ev⟩ := ordered_inj (M := M) (show M.ordered x y = M.ordered u v from e)
    exact eu.symm ▸ ev.symm ▸ r
  exact fun r => (h _).mpr ⟨(hC _).mpr ⟨x,y,xa,yb,rfl⟩,x,y,rfl,r⟩

theorem select_code (p : ∀ i j : Nat, CodeWith M (fun s => Q (s i) (s j)))
    (A B : M.obj) (hb : M.mem b B)
    (total : ∀ x, M.mem x A → (∃ y, Q x y) → ∃ y, M.mem y B ∧ Q x y) :
    ∃ f, M.Map f A B ∧ ∀ x, M.mem x A → (∃ y, Q x y) → Q x (M.app f x) := by
  have test : CodeWith M (fun s => (∃ y, Q (s 1) y) → Q (s 1) (s 0)) :=
    (CodeWith.some (P := fun s y => Q (s 1) y) (p 2 0)).imp (p 1 0)
  obtain ⟨r,h⟩ := CodeWith.rel (Q := fun x y => (∃ z, Q x z) → Q x y) test A B
  apply select h
  intro x hx
  by_cases a : ∃ y, Q x y
  · obtain ⟨y,hy,w⟩ := total x hx a
    exact ⟨y,hy,fun _ => w⟩
  exact ⟨_,hb,fun e => (a e).elim⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

