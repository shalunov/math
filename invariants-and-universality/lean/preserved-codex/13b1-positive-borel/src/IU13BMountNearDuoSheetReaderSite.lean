import IU13BMountNearDuoSheetReaderSpell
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

def Site (N : ZFCModel.{0}) (U Zero Ht k s t β f h : N.obj) :=
  ∃ S, N.mem S Ht ∧ ∃ X, N.mem X U ∧ ∃ p, N.mem p U ∧ ∃ z, N.mem z U ∧
    N.atPair f Zero S ∧ N.Map X k Ht ∧ Slots N Zero S X k β h ∧
    p = N.ordered s t ∧ z = N.ordered p X ∧ N.mem z S

theorem site_code (Zero Ht k s t β f h : Nat) :
    Scope.codesIn (fun N U r => Site N U (r Zero) (r Ht) (r k) (r s) (r t) (r β) (r f) (r h)) := by
  exact Scope.changeCode (Scope.ciBex Ht (Scope.ciSome (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciEntry (f+4) (Zero+4) 3)
    (Scope.ciAnd (Scope.ciMap 2 (k+4) (Ht+4))
    (Scope.ciAnd (slots_code (Zero+4) 3 2 (k+4) (β+4) (h+4))
    (Scope.ciAnd (Scope.ciOrdered 1 (s+4) (t+4))
    (Scope.ciAnd (Scope.ciOrdered 0 1 2)
    (Scope.ciMem 0 3)))))))))) (fun _ _ _ => Iff.rfl)

theorem site_source (tz : M.isTrans Z) (hz : M.mem (M.app Tower ξ) Z)
    (kw : M.mem k M.omega) (c : Crossing e w u p q η ξ args σ f h)
    (tree : M.app h M.empty = M.app f M.empty) (last : M.app h (M.succ k) = β)
    (ind : Indexed M k h) (node : Current.NodeAt M k s t h) :
    Site M Z M.empty (M.app Tower ξ) k s t β f h := by
  have tr := a₀.lev.trans a₀.ord c.nextLevel
  obtain ⟨S,X,sh,hit,xm,slots⟩ := current_tuple tr c.hm kw ind node last
  have eq := tree.symm.trans (map_at c.hm slots.1)
  have zx := tz _ (tz _ hz _ sh) _ hit
  obtain ⟨ps,xs⟩ := ordered_parts tz zx
  exact ⟨S,sh,X,xs,_,ps,_,zx,eq ▸ (c.fm.2 _ M.laws.infinity.1.1).2,xm,slots,rfl,rfl,hit⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
