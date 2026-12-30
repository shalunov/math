import IU13BMountNearRead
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

def Listed (N : ZFCModel.{0}) (L Small Zero One p k : N.obj) :=
  ∀ i, N.mem i k → ∃ j, N.mem j L ∧ j = N.succ i ∧ ∃ x, N.mem x L ∧
    ReadValue N L Small Zero One p j x ∧ ∃ y, N.mem y L ∧ x = N.ordered i y

theorem listed_code (L Small Zero One p k : Nat) :
    Scope.codesIn (fun N _ r => Listed N (r L) (r Small) (r Zero) (r One) (r p) (r k)) :=
  Scope.changeCode (Scope.ciBall k (Scope.ciBex (L+1) (Scope.ciAnd (next_code 1 0)
    (Scope.ciBex (L+2) (Scope.ciAnd (Scope.value_code (L+3) (Small+3) (Zero+3) (One+3) (p+3) 1 0)
      (Scope.ciBex (L+3) (Scope.ciOrdered 1 3 0))))))) (fun _ _ _ => Iff.rfl)

theorem listed_iff (tr : M.isTrans L) (low : M.sub M.omega L)
    (pk : Packs M L Small p h) (kw : M.mem k M.omega) :
    Listed M L Small M.empty M.one p k ↔ Indexed M k h := by
  have step i (ik : M.mem i k) := M.laws.infinity.1.2 _ (M.omega_ord.1 _ kw _ ik)
  constructor
  · intro test i ik
    obtain ⟨_,_,rfl,x,xl,read,y,_,eq⟩ := test i ik
    exact ⟨y,(value_unique tr (pk.1.2 _ (step _ ik)).1 xl (pk.2 _ (step _ ik)) read).trans eq⟩
  intro ind i ik
  obtain ⟨y,eq⟩ := ind i ik
  have iw := step i ik
  have xl := (pk.1.2 _ iw).1
  exact ⟨_,low _ iw,rfl,_,xl,pk.2 _ iw,y,(ordered_parts tr (eq ▸ xl)).2,eq⟩

end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
