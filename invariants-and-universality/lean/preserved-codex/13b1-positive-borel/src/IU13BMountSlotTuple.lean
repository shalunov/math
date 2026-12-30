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


theorem indexed_tuple (ind : Indexed M k h)
    (hm : M.Map h M.omega U) (kw : M.mem k M.omega) (vm : M.Map V k Γ)
    (first : M.app h M.empty = Tree) (last : M.app h (M.succ k) = νL)
    (slots : ∀ z, M.mem z V ↔ ∃ i, M.mem i k ∧ M.atPair h (M.succ i) z) :
    NativeRule6Tuple M Tree V k νL h := by
  refine ⟨first ▸ (hm.2 _ M.laws.infinity.1.1).2,?_,
    last ▸ (hm.2 _ (M.laws.infinity.1.2 _ kw)).2⟩
  intro j y jk jy
  obtain ⟨x,eq⟩ := ind j jk
  have row : M.atPair h (M.succ j) (M.ordered j x) :=
    eq ▸ (hm.2 _ (M.laws.infinity.1.2 _ (M.omega_ord.1 _ kw _ jk))).2
  have entry : M.atPair V j x := (slots _).mpr ⟨_,jk,row⟩
  have xy := (map_at vm entry).symm.trans (map_at vm jy)
  exact xy ▸ row

theorem labels_from_node (delay : Current.Delay M D S Γ Tree)
    (sm : M.Map s k M.two) (hm : M.Map h M.omega U)
    (first : M.app h M.empty = Tree) (node : Current.NodeAt M k s t h) :
    ∃ V, M.Map V k Γ ∧ M.mem (M.ordered (M.ordered s t) V) Tree ∧
      ∀ z, M.mem z V ↔ ∃ i, M.mem i k ∧ M.atPair h (M.succ i) z := by
  obtain ⟨Y,V,Yh,slots,m⟩ := node
  obtain rfl : Y = Tree := (map_at hm Yh).symm.trans first
  obtain ⟨n,_,sn,_,vm,_⟩ := delay.read.mp m
  have eq : n = k := M.laws.ext _ _ fun i =>
    ⟨fun j => (pair_domain sm (sn.2 _ j).2).1,fun j => (pair_domain sn (sm.2 _ j).2).1⟩
  exact ⟨V,eq ▸ vm,m,slots⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
