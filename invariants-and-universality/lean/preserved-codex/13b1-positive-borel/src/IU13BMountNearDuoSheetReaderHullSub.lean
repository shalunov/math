import IU13BMountNearDuoSheetReaderHullApplied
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

theorem Counted.sub_iff (pa : M.mem P A) (tr : M.isTrans P)
    (xa : M.mem x A) (ya : M.mem y A) (xp : M.mem x P) (yp : M.mem y P) :
    M.sub (M.app f x) (M.app f y) ↔ M.sub x y := by
  obtain ⟨j,el,undo,_⟩ := c₁.inverse pa
  have e := el.sub_iff (c₁.section_trans pa tr) tr ((c₁.mem xa pa).mpr xp) ((c₁.mem ya pa).mpr yp)
  rw [undo _ xa xp,undo _ ya yp] at e
  exact e.symm

theorem Counted.triple (va : M.mem (M.ordered (M.ordered x y) z) A) :
    M.mem x A ∧ M.mem y A ∧ M.mem z A ∧
      M.app f (M.ordered (M.ordered x y) z) = M.ordered (M.ordered (M.app f x) (M.app f y)) (M.app f z) := by
  obtain ⟨m,h⟩ := c₁.cut.unpack va
  obtain ⟨a,b⟩ := c₁.cut.unpack m
  exact ⟨a,b,h,by rw [c₁.cut.ordered va,c₁.cut.ordered m]⟩

theorem Counted.fixed_set (ia : M.mem I A) (s : M.sub I M.omega) : M.app f I = I :=
  c₁.cut.fixed ia (sub_bound s) (fun _ x _ => c₁.cut.digit (s _ x))

theorem Counted.sub (ya : M.mem y A) (xa : M.mem x A) (s : M.sub x y) :
    M.sub (M.app f x) (M.app f y) := by
  intro z zx
  obtain ⟨_,va,vx,rfl⟩ := (c₁.cut.graph.image xa).mp zx
  exact (c₁.mem va ya).mpr (s _ vx)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

