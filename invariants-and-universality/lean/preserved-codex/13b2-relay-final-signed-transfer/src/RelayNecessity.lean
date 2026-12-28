import RelayEventLogic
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

variable {α₀ β₁ : Set V.obj → (Nat → V.obj) → Prop}

def necessary (V : ZFCModel.{0}) (P L p : V.obj) (t : Set V.obj → Prop) :=
  ∀ o : OrderOn V P L, ∀ G, Generic (internalOrder o) G → p ∈ G → t G

theorem dNecessary [Countable V.obj] (P L p : Nat) (h : eventCode V α₀) :
    V.D (fun s => necessary V (s P) (s L) (s p) (fun G => α₀ G s)) := by
  obtain ⟨B,b,j⟩ := event_not h
  apply D.congr (P := fun s => ¬ (OrderOn V (s P) (s L) ∧ V.mem (s p) (s P) ∧
    ∃ u, V.mem u (s P) ∧ V.atPair (s L) u (s p) ∧ B (s P) (s L) s u))
  · apply D.neg
    apply D.both
    · exact D.congr (P := fun s => (∀ x, V.mem x (s P) → V.atPair (s L) x x) ∧
        (∀ x y z, V.mem x (s P) → V.mem y (s P) → V.mem z (s P) → V.atPair (s L) x y →
          V.atPair (s L) y z → V.atPair (s L) x z))
        (by int16410) (fun _ => ⟨fun a => ⟨a.1,a.2⟩,fun a => ⟨a.refl,a.transitive⟩⟩)
    apply D.both (D.atom V p P)
    apply D.some
    exact D.both (D.atom V 0 (P+1))
      (D.both (D.atPair V (L+1) 0 (p+1)) (b (P+1) (L+1) 0 (fun i => i+1)))
  intro s
  constructor
  · intro no o G g i
    by_contra n
    obtain ⟨_,u,k⟩ := ((j _ _ o s).2 G g).mp n
    obtain ⟨_,d,r,t⟩ := g.directed _ i _ u
    exact no ⟨o,g.valid _ i,_,g.valid _ d,r.2.2,(j _ _ o s).1 _ _ t.2.1 t.1 t.2.2 k⟩
  rintro a ⟨o,i,_,d,r,t⟩
  obtain ⟨G,g,w⟩ := generate (internalOrder o) d
  exact ((j _ _ o s).2 G g).mpr ⟨_,w,t⟩ (a o _ g (g.weaker _ w _ ⟨d,i,r⟩))

theorem event_mem (V : ZFCModel.{0}) (i j : Nat) :
    eventCode V (fun _ s => V.mem (s i) (s j)) :=
  event_static V _ (fun ι => D.atom V (ι i) (ι j))

theorem event_entry (V : ZFCModel.{0}) (i j k : Nat) :
    eventCode V (fun _ s => V.atPair (s i) (s j) (s k)) :=
  event_static V _ (fun ι => D.atPair V (ι i) (ι j) (ι k))

theorem event_signal (V : ZFCModel.{0}) (i j : Nat) :
    eventCode V (fun G s => s i ∈ projectedHit V (s j) G) :=
  event_ex (event_and (event_read V 0) (event_entry V (j+1) (i+1) 0))

end IU13B2.Dyadic.InternalTree.Loom
