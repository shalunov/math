import IU13BMountNearDuoSheetReaderResponding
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

def Register (N : ZFCModel.{0}) (U τ H C : N.obj) :=
  ∀ i, N.mem i τ → (N.mem i C ↔ RankInaccessibleAt N U i) ∧
    ∀ B, N.mem B U → (N.atPair H i B ↔ WideRank N U i B)

theorem register_code (τ H C : Nat) :
    Scope.codesIn (fun N U r => Register N U (r τ) (r H) (r C)) := by
  exact Scope.changeCode (Scope.ciBall τ (Scope.ciAnd (Scope.ciIff (Scope.ciMem 0 (C+1))
    (native_rank_inaccessible_code 0))
    (Scope.ciAll (Scope.ciIff (Scope.ciEntry (H+2) 1 0)
    (wide_code 1 0))))) (fun _ _ _ => Iff.rfl)

def RegisterAt (N : ZFCModel.{0}) (A τ H C : N.obj) :=
  N.isTrans A ∧ (N.mem τ A ∧ N.mem H A ∧ N.mem C A) ∧ Register N A τ H C

theorem registerAt_code (A τ H C : Nat) :
    Scope.codesIn (fun N _ r => RegisterAt N (r A) (r τ) (r H) (r C)) := by
  have pc := coords_push A τ (coords_push A H (coords_one A C))
  refine Scope.changeCode (localize A (trans_code A) pc (register_code 0 1 2)) ?_
  intro N U r
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  simp only [coord_cons, forall_const]

theorem lift_register {τ H C : M.obj}
    (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (h0 : M.mem τ X) (h1 : M.mem H X) (h2 : M.mem C X)
    (law : Register M X τ H C) :
    Register M P (M.app f τ) (M.app f H) (M.app f C) := by
  let row : Nat → M.obj := push τ (push H (fun _ => C))
  have valid : ∀ i, M.mem (row i) X := push_read h0 (push_read h1 (fun _ => h2))
  exact (transport_local (register_code 0 1 2) el tx tp 2 row h2 (fun i _ => valid i)).mp law

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
