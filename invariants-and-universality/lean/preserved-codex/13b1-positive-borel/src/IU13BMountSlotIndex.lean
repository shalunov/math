import IU13BMountPolicyCodePlaying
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


def Shows (M : ZFCModel.{0}) (k h z : M.obj) :=
  ∃ i, M.mem i (M.succ (M.succ k)) ∧ M.app h i = z

def Indexed (M : ZFCModel.{0}) (k h : M.obj) :=
  ∀ i, M.mem i k → ∃ y, M.app h (M.succ i) = M.ordered i y

theorem Shows.cases (kw : M.mem k M.omega) (hit : Shows M k h z) :
    M.app h M.empty = z ∨ (∃ i, M.mem i k ∧ M.app h (M.succ i) = z) ∨ M.app h (M.succ k) = z := by
  obtain ⟨i,ip,eq⟩ := hit
  rcases (M.mem_succ _ _).mp ip with iq|rfl
  · rcases M.pred _ (M.omega_ord.1 _ (M.laws.infinity.1.2 _ kw) _ iq) with rfl|⟨j,_,rfl⟩
    · exact .inl eq
    refine .inr (.inl ⟨j,?_,eq⟩)
    rcases (M.mem_succ _ _).mp iq with lt|e
    · exact M.omega_ord.2.1 _ kw _ lt _ (at_top _ _)
    exact e ▸ at_top _ _
  exact .inr (.inr eq)

theorem Shows.occurs (perm : Perm M (M.succ (M.succ k)) σ)
    (order : ∀ i, M.mem i (M.succ (M.succ k)) → M.app h i = M.app args (M.app σ i))
    (im : M.mem i (M.succ (M.succ k))) (eq : M.app args i = z) :
    Shows M k h z := by
  obtain ⟨j,jm,ji⟩ := perm.2.2 _ im
  exact ⟨j,jm,(order _ jm).trans ((congrArg (M.app args) ji).trans eq)⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
