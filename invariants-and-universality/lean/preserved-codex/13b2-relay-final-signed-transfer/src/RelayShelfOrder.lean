import RelayShelfTriples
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def exactGraph (V : ZFCModel.{0}) (P L : V.obj) :=
  OrderOn V P L ∧ ∀ z, V.mem z L → ∃ x y, V.mem x P ∧ V.mem y P ∧ z = V.ordered x y

theorem ciExactGraph : codesIn (fun V _ s => exactGraph V (s 0) (s 1)) := by
  apply ciChange (ciAnd (ciAnd (ciBall 0 (ciEntry 2 0 0))
    (ciBall 0 (ciBall 1 (ciBall 2 (ciImp (ciEntry 4 2 1)
      (ciImp (ciEntry 4 1 0) (ciEntry 4 2 0))))))) (ciGraph 0 0 1))
  intro V H t r m
  refine and_congr ?_ Iff.rfl
  exact ⟨fun ⟨k,w⟩ => ⟨k,fun x y z i j => w x i y j z⟩,
    fun a => ⟨a.refl,fun x i y j z => a.transitive x y z i j⟩⟩

def exactGraph.show (h : exactGraph V P L) : Presentation (internalOrder h.1) :=
  (show edgeCut V L P L from fun _ => ⟨fun m => ⟨m,h.2 _ m⟩,And.left⟩).showOrder h.1

theorem InnerHull.exact_order (h : InnerHull V l X A U f) (m : ciExactGraph.choose ∈ l)
    (p : V.mem P A) (q : V.mem L A) :
    exactGraph V (V.app f P) (V.app f L) ↔ exactGraph V P L := by
  let r := push P (V.env L)
  have a : ∀ i, V.mem (r i) A := in_push (V.env L) (fun _ => q) p
  have c : finiteSlots (V.env L) := ⟨[L],fun _ => List.mem_cons_self⟩
  have j := ciExactGraph.choose_spec V U h.c.transitive (V.app f ∘ r)
    (fun i => (h.c.maps.1.2 _ (a i)).1)
  exact (j.symm.trans (h.sat m a)).trans (finiteSlots.full ciExactGraph (c.prepend P))

def readyFor (V : ZFCModel.{0}) (U : V.obj) (l : List Formula) :=
  ∀ P L, V.mem P U → V.mem L U → exactGraph V P L → freePrefix V U P L l

theorem InnerHull.ready [Countable V.obj]
    (h : InnerHull V (ownDense :: requestNames V ((needList V forms).choose ++ l)) X A U f)
    (b : ∀ θ ∈ labelLaws, θ ∈ l) (d : universalVotes V forms A) (u : acceptedLaws forms)
    (m : ciExactGraph.choose ∈ l) : readyFor V U forms := by
  intro Q R p q k
  obtain ⟨P,j,rfl⟩ := h.c.maps.2 Q p
  obtain ⟨L,i,rfl⟩ := h.c.maps.2 R q
  have g := (h.exact_order (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_append_right _ m))) j i).mp k
  exact h.at_prefix (M := g.show) b d u j i

end IU13B2.Dyadic.InternalTree.Loom
