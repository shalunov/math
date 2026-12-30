import IU13BMountSlotRestore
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

structure DeltaRow (a : Materials M δ W θ Tower νL Pool Par) (q E₀ tagger x y : M.obj) : Prop where
  token : M.mem (Frame.packet M E₀ tagger M.empty M.empty) a.codes
  plain : Plain M a.rawStock a.free M.empty q (Frame.packet M E₀ tagger M.empty M.empty)
  valid : M.mem (Frame.raw M E₀ tagger M.empty) a.rawStock
  row : Frame.Row M E₀ M.empty (Frame.Bit (V:=M) (tag M 2) (tag M 3) x y)
  xw : M.mem x M.omega
  yw : M.mem y M.omega
  left : ∀ U g, M.Map g M.omega U → ∀ z, Frame.Read M a.var M.empty a.glob g x z ↔ z = δ
  right : ∀ U g, M.Map g M.omega U → ∀ z, Frame.Read M a.var M.empty a.glob g y z ↔ z = M.app g q

theorem delta_row (a : Materials M δ W θ Tower νL Pool Par) (qw : M.mem q M.omega) :
    ∃ E₀ tagger x y, DeltaRow a q E₀ tagger x y := by
  obtain ⟨_,_,ps⟩ := a.wide
  obtain ⟨nm,vars,ct,idx,rows⟩ := ps.empty_rows
  obtain ⟨x,xw,rx,fx⟩ := uConstant ct
  obtain ⟨y,yw,ry,fy⟩ := uVariable vars qw
  obtain ⟨z,zp⟩ := Frame.blank a.sy rows.ident
  obtain ⟨c,pr,_,row⟩ := Frame.append a.sy rows.ident zp (tag_nat M 2) (tag_nat M 3)
    xw yw (literal_masks M).2.2.1 (fun h => absurd (tag_inj h) (by decide))
    (fun h => (small_tag (by decide : 2 < 5) h).elim)
    (fun h => (small_tag (by decide : 3 < 5) h).elim)
  have cr := Frame.root a.sy rows.ident pr M.laws.infinity.1.1
  refine ⟨c,idx,x,y,(a.prod _).mpr ⟨_,_,cr,nm,rfl⟩,⟨⟨_,cr,rfl⟩,_,rfl,?_⟩,cr,row,xw,yw,rx,ry⟩
  intro i pi
  obtain ⟨iw,fi⟩ := (a.lift _ _ cr nm i).mp pi
  rcases Scope.slot_atom a.rawFree cr false row _ iw fi with l|r
  · exact (fx _ iw l).elim
  rw [fy _ iw r]
  exact (M.mem_succ _ _).mpr (.inr rfl)

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
