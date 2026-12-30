import IU13BMountNearDuoSheetReaderTestCheck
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
variable {Λ Ψ Δ Ξ Φ Φ' Ω' Υ P₀ Q X₀ Y₀ A₀ B₀ Q₀ W₁ R₀ U₀ V₀ Y' : M.obj}


variable {π : M.obj}
open Rule5.Scope

theorem ci_value (a b c d : Nat) :
    Scope.codesIn (fun M P q => ValueAt M P (q a) (q b) (q c) (q d)) :=
  ciSome (ciAnd (ciOrdered 0 (c+1) (d+1)) (ciEntry (a+1) (b+1) 0))

theorem ci_reads (u a b h f g : Nat) :
    Scope.codesIn (fun M _ q => ReadsOn M (q u) (q a) (q b) (q h) (q f) (q g)) :=
  ciBall u (ciBall (a+1) (ciBall (b+2)
    (ciImp (ciEntry (h+3) 2 1) (ciImp (ciEntry (f+3) 1 0) (ciEntry (g+3) 2 0)))))

theorem ci_faithful (a b f : Nat) :
    Scope.codesIn (fun M _ q => Faithful M (q a) (q b) (q f)) :=
  ciBall a (ciBall (a+1) (ciBall (b+2)
    (ciImp (ciEntry (f+3) 2 0) (ciImp (ciEntry (f+3) 1 0) (ciEq 2 1)))))

theorem ci_examine (a b h i f : Nat) :
    Scope.codesIn (fun M P q => Examine M P (q a) (q b) (q h) (q i) (q f)) :=
  ciAll (ciAll (ciAll (ciAll
    (ciImp (ci_value (h+4) 3 2 1) (ciImp (ci_value (i+4) 1 2 0)
      (ciAll (ciAll (ciImp (ciMap 1 4 (a+6)) (ciImp (ciMap 0 4 (b+6))
        (ciImp (ci_reads 4 (a+6) (b+6) 1 (f+6) 0) (ciIff (ciMem 1 5) (ciMem 0 2))))))))))))

theorem ci_store :
    Scope.codesIn (fun M P q => StoreAt M P (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8)) :=
  ciAll (ciImp (ciMap 0 2 3) (ciImp (ci_faithful 2 3 0)
    (ciImp (ci_reads 1 2 3 4 0 5) (ciImp (ci_examine 2 3 6 7 0) (ciEntry 8 9 0)))))

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
