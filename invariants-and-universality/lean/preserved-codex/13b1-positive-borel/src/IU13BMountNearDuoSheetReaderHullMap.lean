import IU13BMountNearDuoSheetReaderHullFrame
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

theorem Counted.value (ga : M.mem g A) (xa : M.mem x A) (m : M.Map g P Y)
    (xp : M.mem x P) : M.mem (M.app g x) A := by
  obtain ⟨y,ya,e⟩ := c₁.lookup _ _ ga xa ⟨_,(m.2 _ xp).2⟩
  rwa [map_at m e]

theorem Counted.map (ga : M.mem g A) (pa : M.mem P A) (ya : M.mem Y A)
    (m : M.Map g P Y) : M.Map (M.app f g) (M.app f P) (M.app f Y) := by
  have rel : M.Rel (M.app f P) (M.app f Y) (M.app f g) (M.atPair (M.app f g)) := by
    refine ⟨?_,fun _ _ _ _ => Iff.rfl⟩
    intro p pg
    obtain ⟨q,qa,qg,rfl⟩ := (c₁.cut.graph.image ga).mp pg
    obtain ⟨i,ip,rfl⟩ := m.1 _ qg
    obtain ⟨ia,va⟩ := c₁.cut.unpack qa
    exact ⟨_,_,(c₁.mem ia pa).mpr ip,(c₁.mem va ya).mpr (m.2 _ ip).1,c₁.cut.ordered qa⟩
  refine (rel.map ?_).1
  intro x xp
  obtain ⟨i,ia,ip,rfl⟩ := (c₁.cut.graph.image pa).mp xp
  have va := c₁.value ga ia m ip
  refine ⟨_,(c₁.mem va ya).mpr (m.2 _ ip).1,(c₁.cut.graph_entry ga ia va).mpr (m.2 _ ip).2,?_⟩
  intro y yY p
  obtain ⟨j,ja,_,rfl⟩ := (c₁.cut.graph.image ya).mp yY
  exact congrArg (M.app f) (map_at m ((c₁.cut.graph_entry ga ia ja).mp p)).symm

theorem Counted.eval (ga : M.mem g A) (pa : M.mem P A) (ya : M.mem Y A)
    (m : M.Map g P Y) (xa : M.mem x A) (xp : M.mem x P) :
    M.app (M.app f g) (M.app f x) = M.app f (M.app g x) :=
  map_at (c₁.map ga pa ya m) ((c₁.cut.graph_entry ga xa (c₁.value ga xa m xp)).mpr (m.2 _ xp).2)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

