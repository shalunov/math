import IU13BMountNearDuoSheetReaderRegisteredIssue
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
def RegisteredOffers (N : ZFCModel.{0}) (U Z Ω R Sat L Pay Table Catalog T k ν η μ β q ar δ Types Dom Ar Γ Codes p b K : N.obj) :=
  ∀ X, N.mem X U → N.Map X k Γ →
    ∀ x, N.mem x Types → ∀ d, N.mem d δ → N.atPair Dom x d → N.atPair Ar x q →
    ∀ D, N.mem D U → LowerRecord N Z Ω R Sat L Pay Table T k X ν η x d D q →
    ∀ w, N.mem w Types → ∀ ξ, N.mem ξ δ → N.mem d ξ → N.atPair Dom w ξ → N.atPair Ar w ar →
    ∀ C, N.mem C U → ∀ a, N.mem a U → w = N.ordered ξ a → a = N.ordered ar C →
    LowerRecord N Z Ω R Sat L Pay Catalog T k X μ β w ξ C ar →
    ∀ z, N.mem z δ → N.mem d z → RankInaccessibleAt N U z →
    ∀ A, N.mem A U → ∀ B, N.mem B U → WideRank N U z A → WideRank N U d B →
    RegisteredIssue N U Ω δ A B z d w Codes ar p b K D ξ

theorem registered_offers_code (Z Ω R Sat L Pay Table Catalog T k ν η μ β q ar δ Types Dom Ar Γ Codes p b K : Nat) :
    Scope.codesIn (fun N U r => RegisteredOffers N U (r Z) (r Ω) (r R) (r Sat) (r L) (r Pay) (r Table) (r Catalog) (r T) (r k) (r ν) (r η) (r μ) (r β) (r q) (r ar) (r δ) (r Types) (r Dom) (r Ar) (r Γ) (r Codes) (r p) (r b) (r K)) := by
  exact Scope.changeCode (Scope.ciAll (Scope.ciImp (Scope.ciMap 0 (k+1) (Γ+1))
    (Scope.ciBall (Types+1) (Scope.ciBall (δ+2) (Scope.ciImp (Scope.ciEntry (Dom+3) 1 0)
    (Scope.ciImp (Scope.ciEntry (Ar+3) 1 (q+3))
    (Scope.ciAll (Scope.ciImp (lowerRecord_code (Z+4) (Ω+4) (R+4) (Sat+4) (L+4) (Pay+4) (Table+4) (T+4) (k+4) 3 (ν+4) (η+4) 2 1 0 (q+4))
    (Scope.ciBall (Types+4) (Scope.ciBall (δ+5) (Scope.ciImp (Scope.ciMem 3 0)
    (Scope.ciImp (Scope.ciEntry (Dom+6) 1 0)
    (Scope.ciImp (Scope.ciEntry (Ar+6) 1 (ar+6))
    (Scope.ciAll (Scope.ciAll (Scope.ciImp (Scope.ciOrdered 3 2 0)
    (Scope.ciImp (Scope.ciOrdered 0 (ar+8) 1)
    (Scope.ciImp (lowerRecord_code (Z+8) (Ω+8) (R+8) (Sat+8) (L+8) (Pay+8) (Catalog+8) (T+8) (k+8) 7 (μ+8) (β+8) 3 2 1 (ar+8))
    (Scope.ciBall (δ+8) (Scope.ciImp (Scope.ciMem 6 0)
    (Scope.ciImp (native_rank_inaccessible_code 0)
    (Scope.ciAll (Scope.ciAll (Scope.ciImp (wide_code 2 1)
    (Scope.ciImp (wide_code 8 0)
    (registered_issue_code (Ω+11) (δ+11) 1 0 2 8 6 (Codes+11) (ar+11) (p+11) (b+11) (K+11) 7 5)))))))))))))))))))))))))) (fun _ _ _ => Iff.rfl)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

