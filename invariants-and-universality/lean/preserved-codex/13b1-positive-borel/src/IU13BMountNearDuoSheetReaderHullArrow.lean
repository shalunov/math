import IU13BMountNearDuoSheetReaderHullMap
import IU13BMountNearDuoSheetReaderHullInverse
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

theorem Counted.arrow (ga : M.mem g A) (pa : M.mem P A) (ya : M.mem Y A)
    (el : Elementary M P Y g) :
    Elementary M (M.app f P) (M.app f Y) (M.app f g) := by
  obtain ⟨j,src,_,down⟩ := c₁.inverse pa
  obtain ⟨k,tgt,up,_⟩ := c₁.inverse ya
  obtain ⟨h,m,eq⟩ := internal_map_compose src.1 el.1
  refine cancel_right tgt (actual_coded_composite_elementary src el m eq) (c₁.map ga pa ya el.1) ?_
  intro i ip
  have ja := (down _ ip).1
  have ji := (src.1.2 _ ip).1
  have r := c₁.eval ga pa ya el.1 ja ji
  rw [(down _ ip).2] at r
  rw [r,eq _ ip]
  exact up _ (c₁.value ga ja el.1 ji) (el.1.2 _ ji).1

theorem Counted.move_iff (ga : M.mem g A) (pa : M.mem P A) (ya : M.mem Y A)
    (m : M.Map g P Y) (xa : M.mem x A) (xp : M.mem x P) :
    M.app (M.app f g) (M.app f x) ≠ M.app f x ↔ M.app g x ≠ x := by
  rw [c₁.eval ga pa ya m xa xp]
  exact not_congr ⟨c₁.cut.injective _ _ (c₁.value ga xa m xp) xa,congrArg (M.app f)⟩

theorem Counted.moves (ga : M.mem g A) (pa : M.mem P A) (ya : M.mem Y A)
    (m : M.Map g P Y) (xa : M.mem x A) (xp : M.mem x P)
    (tr : M.isTrans P) (jump : M.mem x (M.app g x))
    (fix : ∀ z, M.mem z x → M.app g z = z) :
    M.mem (M.app f x) (M.app (M.app f g) (M.app f x)) ∧
    ∀ z, M.mem z (M.app f x) → M.app (M.app f g) z = z := by
  rw [c₁.eval ga pa ya m xa xp]
  refine ⟨(c₁.mem xa (c₁.value ga xa m xp)).mpr jump,?_⟩
  intro z h
  obtain ⟨y,ya',yx,rfl⟩ := (c₁.cut.graph.image xa).mp h
  rw [c₁.eval ga pa ya m ya' (tr _ xp _ yx),fix _ yx]
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

