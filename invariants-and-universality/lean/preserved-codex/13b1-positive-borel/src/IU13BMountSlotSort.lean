import IU13BMountSlotIndex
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


theorem Shows.tree (kw : M.mem k M.omega) (hit : Shows M k h Tree)
    (empty : M.mem (Policies.blank M) Tree) (ind : Indexed M k h)
    (last : M.Ordinal (M.app h (M.succ k))) : M.app h M.empty = Tree := by
  rcases hit.cases kw with e|⟨i,ik,e⟩|e
  · exact e
  · obtain ⟨y,ey⟩ := ind i ik
    exact (no_indexed_blank (y := y) (M.omega_ord.1 _ kw _ ik) ((e.symm.trans ey) ▸ empty)).elim
  rw [e] at last
  exact (pair_not_transitive _ _ (last.2.1 _ empty)).elim

theorem Shows.height (kw : M.mem k M.omega) (hit : Shows M k h νL)
    (ind : Indexed M k h) (o : M.Ordinal νL) (hm : M.Map h M.omega U)
    (node : Current.NodeAt M k s t h) : M.app h (M.succ k) = νL := by
  rcases hit.cases kw with eq|⟨i,ik,eq⟩|eq
  · obtain ⟨Y,a,p,_,m⟩ := node
    have e := (map_at hm p).symm.trans eq
    rw [←e] at o
    exact (pair_not_transitive _ _ (o.2.1 _ m)).elim
  · obtain ⟨y,ey⟩ := ind i ik
    rw [eq.symm.trans ey] at o
    exact (pair_not_transitive _ _ o.1).elim
  exact eq

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
