import IU13BMountNearDuoSheetReaderSpineBounded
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

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)

variable {l : M.obj} {Cₛ : Snapshot M}
variable (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)

variable {π G₁ H₁ P₁ : M.obj}

variable (ex : Execution p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ D K left right z r U p G)
variable (sel : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F H g v ξ π)

variable (it : Iterated M Clock (M.app V μ) U G L O J T A F)

variable {A₀ F₀ R₀ : M.obj}

variable {Q Λ Ψ Δ ι Ξ : M.obj}
variable (atlas : Atlas M δ W d (M.app V μ) L A C)
variable (full : FullOrder M L O J T A F)

variable (col : Columns M L C Q Λ)
variable (qz : M.mem Q (M.app V μ))

open IU13B2.Dyadic
variable (cp : Counted M X A₀ B f)
variable (sp : Spine M A₀ f Λ Ξ)

variable (bound : ∀ i, M.mem i M.omega → M.sub (M.app (M.app f Λ) i) B)
variable (pq : M.mem p Q)

variable (ar : ∀ i j f, StageArrow M Ψ i j f ↔ Narrow M A Λ i j f)
variable (lm : M.Map Λ M.omega Y) (la : M.mem Λ A₀) (ja : M.mem Ψ A₀)
variable (orig : OriginalTreeDiagram M Λ T Ψ Δ)

variable {Y₀ Y₁ W₁ : M.obj}

structure Comparison (M : ZFCModel.{0})
    (δ W d Z Clock Tree p U L T A F Y₀ Y R₀ I X A₀ B f π W' W₁ C Q Λ Ψ Δ Ξ : M.obj) : Prop where
  roots : Atlas M δ W d Z L A C
  inRoot : M.mem Q Z
  cutoff : M.isTrans Q
  large : M.mem δ Q
  cols : Columns M L C Q Λ
  diagram : OriginalTreeDiagram M Λ T Ψ Δ
  edges : ∀ i j f, StageArrow M Ψ i j f ↔ Narrow M A Λ i j f
  full : Reduced M L T A F Y₀ R₀ I X A₀ B f π
  unfolded : ShiftedEdges M δ L T A A₀ f
  localCopy : Reduction M δ Clock Tree p U Λ T Ψ Δ Y R₀ I X A₀ B f (M.app Ξ M.empty) W' W₁
  inverse : Spine M A₀ f Λ Ξ
  copy : Mirrors M L A C T Λ Ψ Ξ f
  dates : M.mem T A₀
  index : M.mem C A₀

include ex it in
theorem Execution.comparison (start : Current.At M Tree M.empty M.empty M.empty)
    (params : List M.obj) :
    ∃ Y₀ Y R₀ I X A₀ B f π W' W₁ C α Λ Ψ Δ Ξ,
      Comparison M δ W d (M.app V μ) Clock Tree p U L T A F Y₀ Y R₀ I X A₀ B f π W' W₁ C
        (M.app V α) Λ Ψ Δ Ξ ∧
      M.mem α μ ∧ Meter p₀ U R₀ ∧ ∀ x ∈ params, M.mem x A₀ := by
  obtain ⟨α,am,qz,tq,dq,lq,tree,tape⟩ := ex.local_rank
  obtain ⟨C,atc⟩ := Execution.atlas ex it
  obtain ⟨Λ,col⟩ := atc.columns ex.ok qz tq
  obtain ⟨Ψ,Δ,orig,arr⟩ := Columns.diagram atc it.full col qz ex.ok
  obtain ⟨Y,lm⟩ := col.typed
  obtain ⟨K₀,k₀⟩ := shift_index M Δ δ
  obtain ⟨I,odd⟩ := odd_indices ex.ok it.net.clk
  obtain ⟨W',W₁,book⟩ := ex.cells odd
  obtain ⟨Y₀,I',R₀,X,A₀,B,f,π,_,oi,mt,prior,ta,pa,ia,_,_,ed,h⟩ :=
    Execution.condense ex it (C :: T :: δ :: K₀ :: Λ :: Ψ :: Δ :: Y :: W' :: W₁ :: params)
  obtain rfl := odd.unique oi
  simp only [List.forall_mem_cons] at h
  obtain ⟨ca,oa,da,ka,la,ja,fa,ya,wa,ba,extra⟩ := h
  have c := prior.frame
  obtain ⟨Ξ,sp⟩ := c.spine lm la ya ex.ok
  obtain ⟨_,rp⟩ := mt.1
  have drop := Meter.contained ex it atc col qz arr mt odd lq
  have cp := Spine.bounded ex it atc col qz c sp tape arr lm la ja orig ca ya fa pa prior.scores rp drop
  have mirror := Spine.mirrors ex it atc col qz c sp cp.rank tape arr lm la ja orig ya
  have old := Execution.odd_rows ex it book odd start
  have sub := odd.located it.net.clk
  have rows := Columns.odd atc col qz arr tree tape ex.tape.2.2 sub old
  have live := c.odd_rows orig rows sub lm ya la ja wa ba ia ta pa
  have shifted := cp.shifted a₁.inc.1.1 da ka k₀ lm orig
  have packed : Reduction M δ Clock Tree p U Λ T Ψ Δ Y R₀ I X A₀ B f (M.app Ξ M.empty) W' W₁ :=
    ⟨cp,lm,odd,book,ta,pa,cp.undo _ ta rows.tree,cp.undo _ pa rows.tape,shifted,rows,live⟩
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    ⟨atc,qz,tq,dq,col,orig,arr,prior,ed,packed,sp,mirror,oa,ca⟩,am,mt,extra⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

