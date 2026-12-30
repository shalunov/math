import IU13BMountNearDuoSheetReaderTrack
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

def IssuedAs (N : ZFCModel.{0}) (U Ω Types Dom Ar Pay : N.obj) :=
  ∀ u, N.mem u Types → ∀ d, N.mem d U → N.atPair Dom u d →
  ∀ q, N.mem q Ω → ∀ j, N.mem j Ω → j = N.succ q → N.atPair Ar u j →
  ∃ B, N.mem B U ∧ ∃ v, N.mem v U ∧ N.atPair Pay u B ∧ v = N.ordered j B ∧ u = N.ordered d v

theorem issuedAs_code (Ω Types Dom Ar Pay : Nat) :
    Scope.codesIn (fun N U r => IssuedAs N U (r Ω) (r Types) (r Dom) (r Ar) (r Pay)) := by
  exact Scope.changeCode (Scope.ciBall Types (Scope.ciAll (Scope.ciImp (Scope.ciEntry (Dom+2) 1 0)
    (Scope.ciBall (Ω+2) (Scope.ciBall (Ω+3) (Scope.ciImp (next_code 1 0)
    (Scope.ciImp (Scope.ciEntry (Ar+4) 3 0)
    (Scope.ciSome (Scope.ciSome (Scope.ciAnd (Scope.ciEntry (Pay+6) 5 1)
    (Scope.ciAnd (Scope.ciOrdered 0 2 1)
    (Scope.ciOrdered 5 4 0)))))))))))) (fun _ _ _ => Iff.rfl)

theorem named_source (tr : M.isTrans Z) (tz : M.mem e₁.atoms.types Z) (names : ExactNames e₁) :
    IssuedAs M Z M.omega e₁.atoms.types e₁.atoms.domain e₁.atoms.arity e₁.payload := by
  rintro u ut d _ ud q qw j _ rfl ar
  have read : u = M.ordered d (M.ordered (M.succ q) (M.app e₁.payload u)) := names _ _ _ ut ud ar
  have ux := tr _ tz _ ut
  rw [read] at ux
  have vz := (ordered_parts tr ux).2
  exact ⟨_,(ordered_parts tr vz).2,_,vz,(e₁.pm.2 _ ut).2,rfl,read⟩

theorem lift_issuedAs {Ω Types Dom Ar Pay : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem Ω X) (h1 : M.mem Types X) (h2 : M.mem Dom X) (h3 : M.mem Ar X) (h4 : M.mem Pay X)
    (law : IssuedAs M X Ω Types Dom Ar Pay) :
    IssuedAs M P (M.app f Ω) (M.app f Types) (M.app f Dom) (M.app f Ar) (M.app f Pay) := by
  let row : Nat → M.obj := push Ω (push Types (push Dom (push Ar (fun _ => Pay))))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (push_read h2 (push_read h3 (fun _ => h4))))
  exact (transport_local (issuedAs_code 0 1 2 3 4) el tx tp 4 row h4 (fun i _ => valid i)).mp law

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
