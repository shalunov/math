import IU13BMountNearDuoSheetReaderScoreBook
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

def Respects (M : ZFCModel.{0}) (P E r : M.obj) :=
  ∀ t, M.mem t P → ∀ u, M.mem u P → ∀ a, M.mem a P → ∀ b, M.mem b P →
    M.atPair E t u → M.atPair r t a → M.atPair r u b → M.mem b a

theorem ci_respects : Scope.codesIn (fun M P v => Respects M P (v 0) (v 1)) :=
  ciAll (ciAll (ciAll (ciAll (ciImp (ciEntry 4 3 2) (ciImp (ciEntry 5 3 1)
    (ciImp (ciEntry 5 2 0) (ciMem 0 1)))))))

theorem Marking.shift (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (dx : M.mem D X) (ex : M.mem E X) (ax : M.mem α X) (rx : M.mem r X)
    (m : Marking M D E α r) :
    Marking M (M.app j D) (M.app j E) (M.app j α) (M.app j r) := by
  have law : Respects M X E r := fun _ _ _ _ _ _ _ _ => m.2.2 _ _ _ _
  have rlaw := (transport_local ci_respects el tx ty 1 (push E (fun _ => r)) rx
    (fun k _ => push_read ex (fun _ => rx) k)).mp law
  have rmap := (transport_local (ciMap 0 1 2) el tx ty 2 (push r (push D (fun _ => α))) ax
    (fun k _ => push_read rx (push_read dx (fun _ => ax)) k)).mp m.2.1
  refine ⟨image_ordinal el tx ty ax m.1,rmap,?_⟩
  intro t u a b tu ta ub
  have ry := (el.1.2 _ rx).1
  have l := ordered_parts ty (ty _ ry _ ta)
  have h := ordered_parts ty (ty _ ry _ ub)
  exact rlaw _ l.1 _ h.1 _ l.2 _ h.2 tu ta ub

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


