import IU13BMountNearDuoSheetReaderHullOddNode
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

theorem Counted.odd_rows (tree : OriginalTreeDiagram M L O J F)
    (rows : Current.OddRows M L O J I W G T p) (sub : M.sub I M.omega)
    (lm : M.Map L M.omega Y) (ya : M.mem Y A)
    (la : M.mem L A) (ja : M.mem J A) (wa : M.mem W A) (ga : M.mem G A) (ia : M.mem I A)
    (ta : M.mem T A) (pa : M.mem p A) :
    Current.OddRows M (M.app f L) O (M.app f J) I (M.app f W) (M.app f G)
      (M.app f T) (M.app f p) := by
  have zw := M.laws.infinity.1.1
  have src := c₁.value la (c₁.cut.hull.digits _ zw) lm zw
  have root := c₁.nth la ya lm zw
  refine ⟨rows.off,?_,?_,?_,rows.index,fun _ _ => c₁.at_odd tree rows sub lm la ja wa ga ia ta pa,
    rows.next,?_⟩
  · rw [root]
    exact (c₁.mem ta src).mpr rows.tree
  · rw [root]
    exact (c₁.mem pa src).mpr rows.tape
  · have m := c₁.map wa ia ga rows.rows
    rwa [c₁.fixed_set ia sub] at m
  have old i (ii : M.mem i I) : ∃ a b c, M.app W i = M.ordered (M.ordered a b) c := by
    obtain ⟨g,h⟩ := tree.arrow _ _ zw (sub _ ii) (.inr (rows.index _ ii))
    obtain ⟨a,b,c,e,_⟩ := rows.node _ _ ii h
    exact ⟨a,b,c,e⟩
  intro i j g s t u s' t' u' ii ij e l r
  have ji := rows.next _ _ ii ij
  have iw := sub _ ii
  have jw := sub _ ji
  obtain ⟨q,qa,edge,rfl⟩ := c₁.preimage_at ja iw jw e
  obtain ⟨_,b,c,_,ba,ca,h,rfl,rfl,rfl⟩ := c₁.recover_cell wa ga ia sub rows.rows ii l (old i ii)
  obtain ⟨_,b',c',_,b'a,c'a,h',rfl,rfl,rfl⟩ := c₁.recover_cell wa ga ia sub rows.rows ji r (old j ji)
  have up := rows.extend _ _ _ _ _ _ _ _ _ ii ij edge h h'
  have im := row_parts (tree.ranks _ iw) h (original_row tree rows iw ii)
  have jm := row_parts (tree.ranks _ jw) h' (original_row tree rows jw ji)
  have ma := c₁.value la (c₁.cut.hull.digits _ iw) lm iw
  have na := c₁.value la (c₁.cut.hull.digits _ jw) lm jw
  have m := (tree.admissible _ _ _ iw jw (.inr ij) edge).1
  rw [c₁.eval qa ma na m ba im.2.1,c₁.eval qa ma na m ca im.2.2]
  have qb := c₁.value qa ba m im.2.1
  exact ⟨c₁.sub b'a qb up.1,fun h => up.2.1 ((c₁.sub_iff na (tree.ranks _ jw) b'a qb
    jm.2.1 (m.2 _ im.2.1).1).mp h),c₁.sub c'a (c₁.value qa ca m im.2.2) up.2.2⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

