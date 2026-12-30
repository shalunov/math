import IU13BMountNearDuoSheetReaderAdvanceStock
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


variable {Q Λ Ψ Δ Ξ Y₀ W₁ D₀ α₀ r₀ : M.obj}
variable (cp : Comparison M δ W d (M.app V μ) Clock Tree p U L T A F Y₀ Y R₀ I X A₀ B f π W' W₁ C Q Λ Ψ Δ Ξ)
variable (tbl : PlaceTable M (M.app f Λ) T (M.app f Ψ) (M.app Ξ M.empty) Q D₀)

variable {S₀ : M.obj}
variable (fr : ScoreFrame p₀ Q S₀ H) (entry : M.mem (M.ordered Q H) (M.app V μ))

variable {ζ₀ ζ₁ g₀ B₁ : M.obj}
variable (sc : Scale M δ H ζ₀ ζ₁ g₀) (lx : M.mem ζ₁ (M.app V μ))

variable {X₂ A₂ B₂ f₂ R₂ π₂ Y₂ I₂ Ξ₂ T₂ : M.obj}
variable (red : Reduced M L T A F Y₂ R₂ I₂ X₂ A₂ B₂ f₂ π₂)
variable (lm : M.Map L M.omega Y₂)
variable (sp : Spine M A₂ f₂ L Ξ₂)
variable (rf : RegularFall M δ L T A C ζ₁ N B₁)
variable (ba : M.mem B₁ A₂) (ya : M.mem T₂ A₂) (bm : M.Map B₁ M.omega T₂)

variable (at₀ : Atlas M δ W d (M.app V μ) L A C)
variable (da : M.mem δ A₂) (na : M.mem N A₂) (nx : M.mem N (M.app V μ))

variable (za : M.mem ζ₁ A₂) (zx : M.mem ζ₁ (M.app V μ))

variable (h₂ : SecondHull M δ L T A F C ζ₁ N B₁ X₂ A₂ B₂ f₂ Ξ₂)
variable (book : IU13B1.Large.levels M ζ₁ N)
variable (hi : M.Ordinal ζ₁)

variable {Z₂ : M.obj} (ct : CutTable M L B₁ C N f₂ Z₂)

variable (s₀ : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F₀ H g v ξ π)

variable (wide : UniformGrades M L δ B₁)
variable {Z₁ : M.obj}

variable (oc : OriginalCuts M L B₁ C N Z₁)

variable (wd₂ : UniformGrades M (M.app f₂ L) (M.app f₂ δ) (M.app f₂ B₁))
open IU16410.ZFCModel.Bank13B2

variable (memory : Remember p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G C N A₂ f₂ L B₁ Z₂ n Aₛ.i σ)
variable (now : Placed M L B₁ f₂ Z₂ (M.app Clock (M.succ n)) X σ)
variable (ready : ReadyReplies p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G A C N A₂ f₂ Z₁ Z₂ B₁)

include ex it at₀ nx h₂ ct oc wd₂ ready in
theorem Front.descend
    (front : Front p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G C N A₂ f₂ L B₁ Z₂ X) :
    ∃ Y, M.mem Y X ∧ Front p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G C N A₂ f₂ L B₁ Z₂ Y := by
  obtain ⟨m',q,mw,pre,S,a,mem⟩ := front
  obtain ⟨S',B',P',F',H',g',v',ξ',π',sel',ia,_,xa,edge,back⟩ := ready _ mw
  obtain rfl := Snapshot.same a sel'.1
  obtain ⟨Y,t,yx,pl,past',all⟩ :=
    Selected.odd_stock ex it at₀ nx h₂ ct sel' oc wd₂ mem pre mw ia back
  have sw := M.laws.infinity.1.2 _ mw
  have uw := M.laws.infinity.1.2 _ (it.net.clk.1.2 _ sw).1
  have jw := (it.net.clk.1.2 _ (M.laws.infinity.1.2 _ sw)).1
  have ij := (Selected.advance ex it sel' mw).1
  obtain ⟨Y',t',yy,pl',fwd⟩ := ReadyCopy.place ex it at₀ nx h₂ ct wd₂ uw ij edge pre pl past'
  obtain ⟨_,_,c⟩ := sel'.2.2.2.1
  have ix := (Selected.forward ex sel').1
  have xo := ord_mem c.turn.ordinal c.turn.newer
  refine ⟨Y',pre.1.stock.trans _ yx _ yy,_,_,sw,pl',B',sel'.2.1,?_⟩
  intro l lw
  rcases (M.mem_succ _ _).mp lw with lt|rfl
  · obtain ⟨τ',Q',h,save,ta,ti,bank,prev⟩ := mem l lt
    have tx := xo.1 _ ix _ ti
    exact ⟨_,_,_,save,ta,c.turn.ordinal.1 _ c.turn.newer _ tx,bank,
      Forward.relay ex at₀ h₂ ct uw jw fwd xa ta (below_top tx) (all _ _ _ ta ti prev)⟩
  exact ⟨_,_,_,Selected.save sel' mw,xa,c.turn.newer,pl,fwd.current⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


