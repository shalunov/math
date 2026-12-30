import IU13BMountNearDuoSheetReaderHullReduced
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

theorem Counted.reduce (full : FullOrder M L O J T G F)
    (lm : M.Map L M.omega Y) (rm : M.Map R M.omega D)
    (drop : Current.EvenDrop M L T G I R)
    (root : ∀ i, M.mem i M.omega → i ≠ M.empty → M.atPair T M.empty i)
    (la : M.mem L A) (ga : M.mem G A) (fa : M.mem F A) (ya : M.mem Y A) (ra : M.mem R A)
    (xa : M.mem x A) (start : M.mem x (M.app L M.empty)) :
    ∃ π, Reduced M L T G F Y R I X A B f π := by
  have room i (iw : M.mem i M.omega) := c₁.value la (c₁.cut.hull.digits _ iw) lm iw
  have read i (iw : M.mem i M.omega) := c₁.nth la ya lm iw
  have tree := c₁.tree la ga fa ya full.trans lm full.tree
  have zero := M.laws.infinity.1.1
  obtain ⟨π,orig,undo,_⟩ := c₁.inverse (room _ zero)
  have dates i j (h : M.atPair T i j) : M.mem i M.omega ∧ M.mem j M.omega := by
    obtain ⟨_,_,z⟩ := (full.strict _ _).mp h
    exact ⟨z.1,z.target⟩
  refine ⟨π,c₁,la,ga,ya,ra,?_,tree,?_,undo,?_,?_,?_,
    c₁.drop la ga ya ra lm rm full.tree dates drop,read,?_⟩
  · have m := c₁.map la c₁.cut.hull.nat ya lm
    rwa [c₁.cut.omega] at m
  · rwa [read _ zero]
  · intro i iw
    rw [read _ iw]
    exact c₁.cut.transitive _ (c₁.cut.maps.1.2 _ (room _ iw)).1
  · intro i iw
    rw [read _ iw]
    exact c₁.small (room _ iw)
  · intro i iw
    have s : TreeStep M T M.empty i := (Classical.em (i = M.empty)).elim (fun e => .inl e.symm) (fun n => .inr (root i iw n))
    obtain ⟨g,h⟩ := tree.arrow _ _ zero iw s
    have m := (tree.admissible _ _ _ zero iw s h).1
    have w : M.mem (M.app f x) (M.app (M.app f L) M.empty) := by
      rw [read _ zero]
      exact (c₁.mem xa (room _ zero)).mpr start
    exact ⟨_,(m.2 _ w).1⟩
  intro i j g iw jw h
  obtain ⟨a,b⟩ := c₁.preserve_arrow ga iw jw full.tree h
  exact ⟨a,b,fun _ w z => c₁.eval a (room _ iw) (room _ jw) ((full.index _ _ _).mp h).map w z⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

