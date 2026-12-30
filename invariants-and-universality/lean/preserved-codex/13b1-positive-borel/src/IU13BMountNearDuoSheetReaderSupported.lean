import IU13BMountNearDuoSheetReaderStrongSupport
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
variable {N : M.obj}
def Supported (M : ZFCModel.{0}) (δ X P N g τ η : M.obj) :=
  ∃ ρ β C B Y j l t L, M.mem τ η ∧ M.mem η ρ ∧
    Mounted M δ X P τ ρ β C B Y j l t L N g ∧
    ∃ Ω d, Ω = M.omega ∧ d = δ ∧ SupportRead M P Ω d C τ j L ρ η

theorem supported (od : M.Ordinal δ) (te : M.mem τ η) (er : M.mem η ρ)
    (cert : Mounted M δ X P τ ρ β C B Y j l t L N g)
    (encl : Encloses M P M.omega ρ L) (tests : AgreementTests M P δ C τ j L ρ η) :
    Supported M δ X P N g τ η := by
  have d := cert.2.2.2.2.1.2.2.2.1
  obtain ⟨Ω,rfl,tr,o,c,_,_,p,r,b,u,_⟩ := cert.2.2.2.2.2.1
  exact ⟨ρ,β,C,B,Y,j,l,t,L,te,er,cert,M.omega,δ,rfl,rfl,tr,o,d,c,r,p,u,b,
    tr _ d _ (od.1 _ cert.2.1 _ er),encl,tests⟩

theorem code_supported (ok : DefaultEmpty M) {δ : M.obj} (od : M.Ordinal δ)
    (X P N g τ η : Nat) :
    CodeWith M (fun q => Supported M δ (q X) (q P) (q N) (q g) (q τ) (q η)) := by
  unfold Supported
  repeat' first
  | apply code_mounted ok od
  | apply code_support ok
  | apply CodeWith.some
  | apply CodeWith.both
  | apply TermWith.mem
  | apply TermWith.eq
  | apply param_var
  | apply param_fixed

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


