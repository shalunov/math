import IU13BMountNearAcross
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

def Contains (N : ZFCModel.{0}) (L Small Zero One p q A : N.obj) :=
  ∀ x, N.mem x A → N.mem x L ∧ ∃ i, N.mem i q ∧ ReadValue N L Small Zero One p i x

theorem contains_code (L Small Zero One p q A : Nat) :
    Scope.codesIn (fun N _ r => Contains N (r L) (r Small) (r Zero) (r One) (r p) (r q) (r A)) :=
  Scope.changeCode (Scope.ciBall A (Scope.ciAnd (Scope.ciMem 0 (L+1))
    (Scope.ciBex (q+1) (Scope.value_code (L+2) (Small+2) (Zero+2) (One+2) (p+2) 0 1))))
    (fun _ _ _ => Iff.rfl)

theorem contains_iff (tr : M.isTrans L) (pk : Packs M L Small p h) (qw : M.mem q M.omega) :
    Contains M L Small M.empty M.one p q A ↔ ∀ x, M.mem x A → ∃ i, M.mem i q ∧ M.app h i = x := by
  constructor
  · intro test x xa
    obtain ⟨xl,i,iq,read⟩ := test x xa
    have iw := M.omega_ord.1 _ qw _ iq
    exact ⟨i,iq,value_unique tr (pk.1.2 _ iw).1 xl (pk.2 _ iw) read⟩
  intro hit x xa
  obtain ⟨i,iq,rfl⟩ := hit x xa
  have iw := M.omega_ord.1 _ qw _ iq
  exact ⟨(pk.1.2 _ iw).1,i,iq,pk.2 _ iw⟩

def Body (N : ZFCModel.{0}) (U δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q Small t Vt B A : N.obj) :=
  ∃ L, N.mem L U ∧ ∃ η, N.mem η U ∧ ∃ p, N.mem p L ∧ ∃ S, N.mem S U ∧ ∃ C, N.mem C U ∧
  LowerUniverse N U L η ∧ Valid N U L Small Ω Zero One p ∧
  Contains N L Small Zero One p q A ∧
  RankedRows N U L Small Ω Zero One Two Three Four Five Six Seven Par Var namedδ δ Raw F EncName q p S t Vt C B

theorem body_code (δ Ω Zero One Two Three Four Five Six Seven Par Var namedδ Raw F EncName q Small t Vt B A : Nat) :
    Scope.codesIn (fun N U r => Body N U (r δ) (r Ω) (r Zero) (r One) (r Two) (r Three) (r Four) (r Five)
      (r Six) (r Seven) (r Par) (r Var) (r namedδ) (r Raw) (r F) (r EncName) (r q) (r Small) (r t) (r Vt) (r B) (r A)) :=
  Scope.changeCode (Scope.ciSome (Scope.ciSome (Scope.ciBex 1 (Scope.ciSome (Scope.ciSome
    (Scope.ciAnd (LowerUniverse_code 4 3)
    (Scope.ciAnd (Valid_code 4 (Small+5) (Ω+5) (Zero+5) (One+5) 2)
    (Scope.ciAnd (contains_code 4 (Small+5) (Zero+5) (One+5) 2 (q+5) (A+5))
    (RankedRows_code 4 (Small+5) (Ω+5) (Zero+5) (One+5) (Two+5) (Three+5) (Four+5) (Five+5)
      (Six+5) (Seven+5) (Par+5) (Var+5) (namedδ+5) (δ+5) (Raw+5) (F+5) (EncName+5)
      (q+5) 2 1 (t+5) (Vt+5) 0 (B+5)))))))))) (fun _ _ _ => Iff.rfl)

end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
