import IU13BMountNearDuoSheetReaderDescent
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

variable (tree : Grove M L O J) (drop : LocalDrop M L O J I B)
include tree drop
theorem LocalDrop.all : ∀ j, M.mem j M.omega → FallsAt M L O J I B j := by
  refine strong_dates (P := FallsAt M L O J I B) (code_falls_at tree.ok L O J I B) ?_
  intro j jw ih i f line even
  rcases line.view with ⟨rfl,_⟩|⟨_,nz,g,prev,comp⟩
  · exact ⟨even,.inl rfl⟩
  obtain ⟨ev,decrease⟩ := drop.falls j jw even nz
  obtain ⟨left,old⟩ := ih _ (tree.parent _ jw nz) _ _ prev ev
  refine ⟨left,.inr ?_⟩
  obtain ⟨xi,ord⟩ := drop.shape _ line.1 left
  rw [comp _ xi]
  rcases old with e|lt
  · subst i
    have id := (prev.view.resolve_right (fun a => a.1 rfl)).2
    rw [id.2 _ xi]
    exact decrease
  have el := tree.edge j jw
  have tx := tree.trans _ prev.target
  have mem := (el.mem_iff (drop.shape _ prev.target ev).1 (prev.map.2 _ xi).1).mpr lt
  have ord' := image_ordinal (tree.sound j jw _ _ line).1 (tree.trans _ line.1) (tree.trans j jw) xi ord
  rw [comp _ xi] at ord'
  exact ord'.1 _ mem _ decrease

theorem LocalDrop.exact (full : FullOrder M L O J T A F) (map : M.Map B M.omega D) :
    Current.EvenDrop M L T A I B := by
  refine ⟨fun i iw h => ⟨_,(drop.shape _ iw h).1,(map.2 _ iw).2⟩,?_⟩
  intro i j f x y _ ev ij ff xx yy
  have line := (full.index _ _ _).mp ff
  have ji := ((full.strict _ _).mp ij).1
  rw [←map_at map xx,←map_at map yy]
  exact (drop.all tree j line.target i f line ev).2.resolve_left (fun e => not_self M _ (e ▸ ji))
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

