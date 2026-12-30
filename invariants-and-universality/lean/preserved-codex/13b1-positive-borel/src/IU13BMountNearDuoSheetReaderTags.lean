import IU13BMountNearDuoSheetReaderSharing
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

def Tags (N : ZFCModel.{0}) (U E Dom Ar Pay δ n z₀ z₁ K c : N.obj) :=
  ∀ u, N.mem u E → ∀ d, N.mem d δ → N.atPair Dom u d → N.atPair Ar u n →
    ∀ τ, N.mem τ d → RankInaccessibleAt N U τ →
      ∀ B, N.mem B U → N.atPair Pay u B → Tagged N z₀ z₁ K d c B

theorem tags_code (E Dom Ar Pay δ n z₀ z₁ K c : Nat) :
    Scope.codesIn (fun N U r => Tags N U (r E) (r Dom) (r Ar) (r Pay) (r δ) (r n) (r z₀) (r z₁) (r K) (r c)) := by
  exact Scope.changeCode (Scope.ciBall E (Scope.ciBall (δ+1) (Scope.ciImp (Scope.ciEntry (Dom+2) 1 0)
    (Scope.ciImp (Scope.ciEntry (Ar+2) 1 (n+2))
    (Scope.ciBall 0 (Scope.ciImp (native_rank_inaccessible_code 0)
    (Scope.ciAll (Scope.ciImp (Scope.ciEntry (Pay+4) 3 0)
    (tagged_code (z₀+4) (z₁+4) (K+4) 2 (c+4) 0))))))))) (fun _ _ _ => Iff.rfl)

theorem lift_tags {E Dom Ar Pay δ n z₀ z₁ K c : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem E X) (h1 : M.mem Dom X) (h2 : M.mem Ar X) (h3 : M.mem Pay X) (h4 : M.mem δ X) (h5 : M.mem n X) (h6 : M.mem z₀ X) (h7 : M.mem z₁ X) (h8 : M.mem K X) (h9 : M.mem c X)
    (law : Tags M X E Dom Ar Pay δ n z₀ z₁ K c) :
    Tags M P (M.app f E) (M.app f Dom) (M.app f Ar) (M.app f Pay) (M.app f δ) (M.app f n) (M.app f z₀) (M.app f z₁) (M.app f K) (M.app f c) := by
  let row : Nat → M.obj := push E (push Dom (push Ar (push Pay (push δ (push n (push z₀ (push z₁ (push K (fun _ => c)))))))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (push_read h4 (push_read h5 (push_read h6 (push_read h7 (push_read h8 (fun _ => h9)))))))))
  exact (transport_local (tags_code 0 1 2 3 4 5 6 7 8 9) el tx tp 9 row h9 (fun i _ => valid i)).mp law

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
