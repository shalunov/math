import IU13BMountSlotBoard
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


variable {J₀ J₁ I₀ I₁ Q₀ F₀ A₀ f₀ S₀ B₀ g₀ A₁ f₁ S₁ B₁ g₁ : M.obj}


open IU13B1.NativeGstar.Rule5Mount
variable {B₀₀ : Rule5Mount.Book M} {I Z₀ O append raw₀ typed : M.obj}

variable {E' : M.obj}

def replaceA (d : Rule5Mount.Book M) (A : M.obj) := {d with A := A}

theorem phase_extend
    (mount : Mounted M (OfferedAt e C E) e.payload a₀.marks M.two B₀₀)
    (inc : M.sub E E') :
    ∃ A, Mounted M (OfferedAt e C E') e.payload a₀.marks M.two (replaceA B₀₀ A) ∧
      M.sub B₀₀.A A := by
  obtain ⟨A,phase,rows⟩ :=
    NativeGstar.actual_original_phase_A (OfferedAt e C E') (Moves:=B₀₀.Moves) (Ranked:=B₀₀.Ranked)
      (rankX:=M.two) e.pm e.auth mount.len mount.prev mount.lens mount.words mount.subtypes mount.inputs
  refine ⟨A,⟨mount.histories,mount.len,mount.tape,mount.decode,mount.prev,mount.lens,mount.words,
    mount.subtypes,mount.inputs,mount.reads,mount.moves,mount.packets,mount.ranked,phase,rows⟩,?_⟩
  intro z zm
  obtain ⟨h,y,hh,ym,rfl⟩ := mount.phase.1 _ zm
  obtain ⟨r,rec₀,eq,eq',leg⟩ := (mount.rows _ hh _ ym).mp zm
  obtain ⟨nw,kw,tm,ut,ar,el,rest⟩ := leg
  exact (rows _ hh _ ym).mpr ⟨r,rec₀,eq,eq',nw,kw,tm,ut,ar,inc _ el,rest⟩

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
