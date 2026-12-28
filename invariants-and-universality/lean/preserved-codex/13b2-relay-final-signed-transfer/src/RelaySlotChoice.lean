import RelayUniformSlot
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def slotChoice (V : ZFCModel.{0}) (T a H : V.obj) (θ : Formula) (x p w : V.obj) :=
  Construction.Row V T a p w ∧ ∀ r v, V.atPair H r p → Construction.Row V T a r v →
    offers V θ H x r v → canOffer V θ H x r w

theorem dSlotChoice (V : ZFCModel.{0}) (θ : Formula) (T a H x p w : Nat) :
    V.D (fun s => slotChoice V (s T) (s a) (s H) θ (s x) (s p) (s w)) := by
  unfold slotChoice
  apply D.both (Construction.dRow V T a p w)
  apply D.every; apply D.every
  apply D.imp (D.atPair V (H+2) 1 (p+2))
  apply D.imp (Construction.dRow V (T+2) (a+2) 1 0)
  apply D.imp (dOffer V θ (H+2) (x+2) 1 0)
  exact dCanOffer V θ (H+2) (x+2) 1 (w+2)

theorem offer_transport (M : Presentation O) (g : Generic O G)
    (l : g.name v = g.name w) (r₀ : r ∈ G) (h : offers V φ M.edges x r v) :
    ∃ t ∈ G, offers V φ M.edges x t w := by
  have f := (satisfaction M g φ (Arg V v x x)).mpr ⟨r,r₀,h⟩
  have eq : g.name ∘ Arg V v x x = g.name ∘ Arg V w x x := by
    funext i; cases i with
    | zero => exact l
    | succ => rfl
  rw [eq] at f
  exact (satisfaction M g φ (Arg V w x x)).mp f

theorem slotChoice_of_child [Countable V.obj] (it : Iteration V P L T D₀)
    (j : V.mem a V.omegaTwo) (c : Cut V P a Q) (e : Rise.Restricted V L Q H)
    (z : V.atPair T p (V.ordered a w)) (d : Screen V Q H p U)
    (k : ∀ t, V.mem t U → choosesSlot V T a H φ x t (V.app F t))
    (eq : ∀ t, V.mem t U → ∀ {I} (g : Generic (internalOrder (cut_order it.orderOn c)) I),
       t ∈ I → g.name w = g.name (V.app F t)) : slotChoice V T a H φ x p w := by
  let M : Presentation (internalOrder (cut_order it.orderOn c)) := ⟨Q,H,fun _ => Iff.rfl,e⟩
  refine ⟨z,?_⟩
  intro r v l hv h
  have lr := (M.edge _ _).mp l
  obtain ⟨G,g,rg⟩ := generate _ lr.1
  obtain ⟨t,tg,tu⟩ := Rise.selected M g (g.weaker _ rg _ lr) d
  have ft : offers V φ H x t (V.app F t) := by
    refine (k t tu).2.resolve_right ?_
    intro hn
    obtain ⟨b,_,br,bt⟩ := g.directed _ rg _ tg
    exact hn ⟨b,v,(M.edge _ _).mpr bt,strengthen_t it j c br.2.1 br.1 br.2.2 hv,
      offer_mono (M := M) h br⟩
  obtain ⟨u,ug,o⟩ := offer_transport M g (eq t tu g tg).symm tg ft
  obtain ⟨b,_,br,bu⟩ := g.directed _ rg _ ug
  exact ⟨b,(M.edge _ _).mpr br,offer_mono (M := M) o bu⟩

end IU13B2.Dyadic.InternalTree.Loom
