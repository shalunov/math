import IU13BMountWitnessPreserve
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

theorem image_ordered (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (ab : M.mem (M.ordered a b) X) :
    M.app f (M.ordered a b) = M.ordered (M.app f a) (M.app f b) := by
  obtain ⟨ax,bx⟩ := ordered_parts tx ab
  let row := push a (fun _ => b)
  have sm : ∀ i, i < 2 → M.mem (row i) X := by
    rintro (_ | i) _
    · exact ax
    exact bx
  exact (transport_local (ciOrdered 2 0 1) el tx tp 2 row ab sm).mp rfl

theorem push_read {row : Nat → M.obj} (entry : M.mem a X) (tail : ∀ i, M.mem (row i) X) :
    ∀ i, M.mem (push a row i) X := by
  rintro (_|i)
  · exact entry
  exact tail i

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
