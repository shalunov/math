import IU13BMountNearDuoSheetReaderSuccessor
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

def RankChain (N : ZFCModel.{0}) (δ D R : N.obj) :=
  (∀ i, N.mem i δ → ∃ L, N.mem L R ∧ Val N D i L ∧ N.isTrans L ∧ N.sub i L ∧
    ∀ j, N.mem j δ → N.mem j i → ∀ K, N.mem K R → N.atPair D j K → N.sub K L) ∧
    (∀ x, N.mem x R → ∃ i, N.mem i δ ∧ ∃ L, N.mem L R ∧ N.atPair D i L ∧ N.mem x L)

theorem rankchain_code (δ D R : Nat) :
    Scope.codesIn (fun N _ r => RankChain N (r δ) (r D) (r R)) := by
  exact Scope.changeCode (Scope.ciAnd (Scope.ciBall δ (Scope.ciBex (R+1) (Scope.ciAnd (val_code (D+2) 1 0)
    (Scope.ciAnd (trans_code 0)
    (Scope.ciAnd (Scope.ciSub 1 0)
    (Scope.ciBall (δ+2) (Scope.ciImp (Scope.ciMem 0 2)
    (Scope.ciBall (R+3) (Scope.ciImp (Scope.ciEntry (D+4) 1 0)
    (Scope.ciSub 0 2))))))))))
    (Scope.ciBall R (Scope.ciBex (δ+1) (Scope.ciBex (R+2) (Scope.ciAnd (Scope.ciEntry (D+3) 1 0)
    (Scope.ciMem 2 0)))))) (fun _ _ _ => Iff.rfl)
theorem lift_rankchain {δ D R : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem δ X) (h1 : M.mem D X) (h2 : M.mem R X)
    (law : RankChain M δ D R) :
    RankChain M (M.app f δ) (M.app f D) (M.app f R) := by
  let row : Nat → M.obj := push δ (push D (fun _ => R))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (fun _ => h2))
  exact (transport_local (rankchain_code 0 1 2) el tx tp 2 row h2 (fun i _ => valid i)).mp law

theorem rank_chain (inc : Inaccessible M δ) (lev : levels M δ W) :
    RankChain M δ W (M.app W δ) := by
  have map := lev.1.choose_spec
  have row i (id : M.mem i δ) : M.mem (M.app W i) (M.app W δ) :=
    (lev.2 _ (at_top _ _) _).mpr ⟨i,id,fun _ a => a⟩
  constructor
  · intro i id
    refine ⟨_,row _ id,val_at map (below_top id),lev.trans inc.1.1 (below_top id),
      lev.ordinals inc.1.1 (below_top id),?_⟩
    intro j _ ji K _ hit
    rw [←map_at map hit]
    exact lev.mono inc.1.1 (below_top id) ji
  intro x xr
  obtain ⟨b,hb,l⟩ := (lev.2 _ (at_top _ _) _).mp xr
  have k := regular_limit inc.2.2.1 inc.2.1 _ hb
  exact ⟨_,k,_,row _ k,(map.2 _ (below_top k)).2,
    (lev.2 _ (below_top k) _).mpr ⟨b,at_top M b,l⟩⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
