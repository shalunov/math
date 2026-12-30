import IU13BMountNearDuoSheetReaderMirrors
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

include ex it atlas col qz cp sp pq ar lm la ja orig in
theorem Spine.bounded (ca : M.mem C A₀) (ya : M.mem Y A₀) (fa : M.mem Δ A₀)
    (pa : M.mem p A₀) (ra : M.mem R₀ A₀) (rp : M.Map R₀ M.omega W')
    (drop : Current.EvenDrop M Λ T Ψ I R₀) :
    Reduced M Λ T Ψ Δ Y R₀ I X A₀ B f (M.app Ξ M.empty) := by
  have room i (iw : M.mem i M.omega) := cp.value la (cp.cut.hull.digits _ iw) lm iw
  have read i (iw : M.mem i M.omega) := cp.nth la ya lm iw
  have dates i j (h : M.atPair T i j) : M.mem i M.omega ∧ M.mem j M.omega := by
    obtain ⟨_,_,z⟩ := (it.full.strict _ _).mp h
    exact ⟨z.1,z.target⟩
  have m := cp.map la cp.cut.hull.nat ya lm
  rw [cp.cut.omega] at m
  have order := cp.tree la ja fa ya it.full.trans lm orig
  have base := M.laws.infinity.1.1
  have sub i (iw : M.mem i M.omega) : M.sub (M.app (M.app f Λ) i) B := by
    rw [read _ iw]
    exact cp.cut.transitive _ (cp.cut.maps.1.2 _ (room _ iw)).1
  refine ⟨cp,la,ja,ya,ra,m,order,sp.raised _ base,sp.higher _ base,sub,?_,?_,
    cp.drop la ja ya ra lm rp orig dates drop,read,?_⟩
  · exact fun i iw => ZFCModel.trans (sub_bound (sub _ iw)) cp.cut.count
  · intro i iw
    obtain ⟨_,cm⟩ := atlas.table
    have ch := cp.value ca (cp.cut.hull.digits _ iw) cm iw
    have pc := cp.value ch pa (atlas.stage _ iw).1.1 ex.tape.2.1
    have q := Columns.contains atlas col iw pq qz ex.tape.2.1
    rw [read _ iw]
    exact ⟨_,(cp.mem pc (room _ iw)).mpr q⟩
  intro i j g iw jw e
  obtain ⟨ha,ea⟩ := cp.preserve_arrow ja iw jw orig e
  obtain ⟨_,_,gm,_⟩ := (ar _ _ _).mp e
  exact ⟨ha,ea,fun _ w z => cp.eval ha (room _ iw) (room _ jw) gm w z⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

