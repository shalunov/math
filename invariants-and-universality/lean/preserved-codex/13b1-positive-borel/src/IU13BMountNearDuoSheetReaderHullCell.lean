import IU13BMountNearDuoSheetReaderHullSub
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

theorem Counted.node_image (wa : M.mem W A) (ga : M.mem G A) (ia : M.mem I A)
    (sub : M.sub I M.omega) (m : M.Map W I G) (ii : M.mem i I)
    (e : M.app W i = M.ordered (M.ordered s t) u) :
    M.mem s A ∧ M.mem t A ∧ M.mem u A ∧
    M.app (M.app f W) i = M.ordered (M.ordered (M.app f s) (M.app f t)) (M.app f u) := by
  have iw := sub _ ii
  have a := c₁.cut.hull.digits _ iw
  have r := c₁.value wa a m ii
  have eq := c₁.eval wa ia ga m a ii
  rw [e] at r
  rw [c₁.cut.digit iw,e,(c₁.triple r).2.2.2] at eq
  exact ⟨(c₁.triple r).1,(c₁.triple r).2.1,(c₁.triple r).2.2.1,eq⟩

theorem Counted.recover_cell (wa : M.mem W A) (ga : M.mem G A) (ia : M.mem I A)
    (sub : M.sub I M.omega) (m : M.Map W I G) (ii : M.mem i I)
    (e : M.app (M.app f W) i = M.ordered (M.ordered s t) u)
    (old : ∃ a b c, M.app W i = M.ordered (M.ordered a b) c) :
    ∃ a b c, M.mem a A ∧ M.mem b A ∧ M.mem c A ∧
      M.app W i = M.ordered (M.ordered a b) c ∧ M.app f a = s ∧ M.app f b = t ∧ M.app f c = u := by
  obtain ⟨a,b,c,h⟩ := old
  obtain ⟨aa,ba,ca,v⟩ := c₁.node_image wa ga ia sub m ii h
  obtain ⟨q,r⟩ := ordered_inj (M := M) (v.symm.trans e)
  obtain ⟨x,y⟩ := ordered_inj (M := M) q
  exact ⟨a,b,c,aa,ba,ca,h,x,y,r⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

