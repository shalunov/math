import IU13BMountNearDuoSheetReaderGrove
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

variable (tree : Grove M L O J)
include tree
theorem Grove.dates : ∀ j, M.mem j M.omega → Certified M L O J j := by
  refine strong_dates (P := Certified M L O J) (code_certified tree.ok L O J) ?_
  intro j jw ih i f line
  rcases line.view with ⟨e,_⟩|⟨_,nz,_,prev,_⟩
  · exact .inr e.symm
  have pj := tree.parent j jw nz
  rcases ih _ pj _ _ prev with low|e
  · exact .inl (M.omega_ord.2.1 _ jw _ pj _ low)
  exact .inl (e.symm ▸ pj)

theorem Grove.sound : ∀ j, M.mem j M.omega → LineSound M L O J j := by
  refine strong_dates (P := LineSound M L O J) (code_sound tree.ok L O J) ?_
  intro j jw ih i f line
  rcases line.view with ⟨rfl,id⟩|⟨ne,nz,g,prev,eq⟩
  · refine ⟨id.elementary,fun _ l => ?_⟩
    exact id.unique (l.view.resolve_right (fun h => h.1 rfl)).2
  have pj := tree.parent j jw nz
  obtain ⟨el,uniq⟩ := ih _ pj _ _ prev
  refine ⟨actual_coded_composite_elementary el (tree.edge j jw) line.map eq,?_⟩
  intro f' l
  obtain ⟨_,_,g',p',e⟩ := l.view.resolve_left (fun h => ne h.1)
  obtain rfl := uniq g' p'
  exact M.map_ext line.map l.map (fun _ xx => (eq _ xx).trans (e _ xx).symm)
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

