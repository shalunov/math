import IU13BMountNearCarry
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

theorem local_separation (N : ZFCModel.{0}) (φ : Formula) (U : Nat) (r : Nat → Nat) :
    N.D (fun s => sharpClassSat N.mem (fun y => N.mem y (s U)) (s ∘ r) φ) := by
  induction φ generalizing U r with
  | eq i j => exact D.equal N (r i) (r j)
  | mem i j => exact D.atom N (r i) (r j)
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | imp _ _ ih jh => exact (ih U r).imp (jh U r)
  | all p ih =>
    have val := ih (U+1) (push 0 (fun n => r n + 1))
    change N.D (fun s => ∀ x, N.mem x (s U) → sharpClassSat N.mem (fun y => N.mem y (s U)) (push x (s ∘ r)) p)
    apply D.every
    apply D.imp (D.atom N 0 (U+1))
    apply val.congr
    intro s
    have eq : s ∘ push 0 (fun n => r n + 1) =
        push (s 0) ((fun i => s (i+1)) ∘ r) := by
      funext n
      cases n <;> rfl
    rw [eq]

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
