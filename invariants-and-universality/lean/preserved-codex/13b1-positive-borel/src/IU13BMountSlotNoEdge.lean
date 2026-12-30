import IU13BMountSlotPrint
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

open Rule5.HistoryMark Rule5.Frame.Uniform
variable {tagger E₀ : M.obj}
variable (row : DeltaRow a₀ q E₀ tagger x y)
include row

theorem DeltaRow.no_child {d : Nat} (d2 : d ≠ 2) (d3 : d ≠ 3)
    (rr : M.Rel a₀.rawStock a₀.rawStock R (fun c v => Scope.rootChild M c (tag M d) v))
    (lift : M.Rel a₀.codes a₀.codes F (frozenPacketEdge M R))
    (hit : M.atPair F (Frame.packet M E₀ tagger M.empty M.empty) i) : False := by
  obtain ⟨_,_,_,eq,_,rd⟩ := (lift.2 _ _ row.token (Scope.frozen_target lift hit)).mp hit
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=M) eq
  obtain ⟨j,_,hj⟩ := Scope.root_child_iff.mp
    ((rr.2 _ _ row.valid (Scope.frozen_target rr rd)).mp rd)
  exact ((row.row _ j).mp hj).elim (fun e => d2 (tag_inj e.1)) (fun e => d3 (tag_inj e.1))

theorem DeltaRow.operand {d : Nat}
    (rl : M.Rel a₀.rawStock M.omega R (fun c v => Scope.rootOperand M c (tag M d) v)) :
    M.atPair R (Frame.raw M E₀ tagger M.empty) i ↔ (d = 2 ∧ i = x) ∨ (d = 3 ∧ i = y) := by
  constructor
  · intro r
    have h := Scope.root_operand_iff.mp ((rl.2 _ _ row.valid (Scope.frozen_target rl r)).mp r)
    exact ((row.row _ _).mp h).imp (fun h => ⟨tag_inj h.1,h.2⟩) (fun h => ⟨tag_inj h.1,h.2⟩)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact (rl.2 _ _ row.valid row.xw).mpr (Scope.root_operand_iff.mpr
        ((row.row _ _).mpr (.inl ⟨rfl,rfl⟩)))
    · exact (rl.2 _ _ row.valid row.yw).mpr (Scope.root_operand_iff.mpr
        ((row.row _ _).mpr (.inr ⟨rfl,rfl⟩)))

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
