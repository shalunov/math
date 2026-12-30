import IU13BMountSlotNoEdge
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

theorem DeltaRow.atomic (gm : M.Map g M.omega U) :
    globalFrozenAtomic M a₀.el a₀.er a₀.ml a₀.mr a₀.mkTag Par a₀.var a₀.glob M.empty
      (Frame.raw M E₀ tagger M.empty) g ↔ M.mem δ (M.app g q) := by
  have read {N : M.obj} (un : frozenNameUnion M M.empty a₀.glob N) (i v : M.obj) :
      frozenRead M a₀.var N g i v ↔ Frame.Read M a₀.var M.empty a₀.glob g i v :=
    or_congr Iff.rfl (un _)
  obtain ⟨el,_,ml,mr,mk,_⟩ := a₀.dec
  constructor
  · rintro ⟨N,un,(⟨i,j,v,l,_⟩|⟨i,j,v,z,l,r,a,b,h⟩|⟨i,v,l,_⟩)⟩
    · rcases (row.operand el).mp l with h|h
      · exact ((by decide : 0 ≠ 2) h.1).elim
      · exact ((by decide : 0 ≠ 3) h.1).elim
    · obtain rfl : i = x := ((row.operand ml).mp l).elim And.right
        (fun e => ((by decide : 2 ≠ 3) e.1).elim)
      obtain rfl : j = y := ((row.operand mr).mp r).elim
        (fun e => ((by decide : 3 ≠ 2) e.1).elim) And.right
      rwa [(row.left _ _ gm _).mp ((read un _ _).mp a),
        (row.right _ _ gm _).mp ((read un _ _).mp b)] at h
    · rcases (row.operand mk).mp l with h|h
      · exact ((by decide : 4 ≠ 2) h.1).elim
      · exact ((by decide : 4 ≠ 3) h.1).elim
  · intro h
    obtain ⟨N,un⟩ := frozen_name_union_exists M M.empty a₀.glob
    exact ⟨N,un,.inr (.inl ⟨x,y,δ,M.app g q,(row.operand ml).mpr (.inl ⟨rfl,rfl⟩),
      (row.operand mr).mpr (.inr ⟨rfl,rfl⟩),(read un _ _).mpr ((row.left _ _ gm _).mpr rfl),
      (read un _ _).mpr ((row.right _ _ gm _).mpr rfl),h⟩)⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
