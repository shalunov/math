import RelayPriorFilter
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

def eventCode (V : ZFCModel.{0}) (α₀ : Set V.obj → (Nat → V.obj) → Prop) :=
  ∃ B : V.obj → V.obj → (Nat → V.obj) → V.obj → Prop,
    (∀ (P L p : Nat) (ι : Nat → Nat), V.D (fun s => B (s P) (s L) (s ∘ ι) (s p))) ∧
    ∀ P L, ∀ o : OrderOn V P L, ∀ s,
      (∀ p q, V.mem p P → V.mem q P → V.atPair L q p → B P L s p → B P L s q) ∧
      ∀ G, Generic (internalOrder o) G → (α₀ G s ↔ ∃ p ∈ G, B P L s p)

variable {α₀ β₁ : Set V.obj → (Nat → V.obj) → Prop}

theorem event_change (h : eventCode V α₀) (t : ∀ G s, α₀ G s ↔ β₁ G s) : eventCode V β₁ := by
  have eq : α₀ = β₁ := funext fun G => funext fun s => propext (t G s)
  exact eq ▸ h

theorem event_static (V : ZFCModel.{0}) (P : (Nat → V.obj) → Prop)
    (k : ∀ ι : Nat → Nat, V.D (fun s => P (s ∘ ι))) :
    eventCode V (fun _ s => P s) := by
  refine ⟨fun _ _ s _ => P s,fun _ _ _ ι => k ι,?_⟩
  intro Y L o s
  refine ⟨fun _ _ _ _ _ a => a,?_⟩
  intro G g
  obtain ⟨_,m⟩ := g.nonempty
  exact ⟨fun h => ⟨_,m,h⟩,fun ⟨_,_,h⟩ => h⟩

theorem event_read (V : ZFCModel.{0}) (i : Nat) :
    eventCode V (fun G s => s i ∈ G) := by
  refine ⟨fun P L s p => V.mem (s i) P ∧ V.atPair L p (s i),?_,?_⟩
  · intro P L p ι
    exact D.both (D.atom V (ι i) P) (D.atPair V L p (ι i))
  intro P L o s
  refine ⟨fun _ _ a b t m => ⟨m.1,o.transitive _ _ _ b a m.1 t m.2⟩,?_⟩
  intro G g
  exact ⟨fun m => ⟨_,m,g.valid _ m,o.refl _ (g.valid _ m)⟩,fun ⟨_,m,h⟩ =>
    g.weaker _ m _ ⟨g.valid _ m,h⟩⟩

theorem event_and (h : eventCode V α₀) (k : eventCode V β₁) :
    eventCode V (fun G s => α₀ G s ∧ β₁ G s) := by
  obtain ⟨B,b,j⟩ := h
  obtain ⟨C,c,l⟩ := k
  refine ⟨fun P L s p => B P L s p ∧ C P L s p,
    fun _ _ _ _ => D.both (b _ _ _ _) (c _ _ _ _),?_⟩
  intro P L o s
  obtain ⟨a,a'⟩ := j P L o s
  obtain ⟨d,d'⟩ := l P L o s
  refine ⟨fun _ _ m n r i => ⟨a _ _ m n r i.1,d _ _ m n r i.2⟩,?_⟩
  intro G g
  dsimp only
  rw [a' G g,d' G g]
  constructor
  · rintro ⟨⟨_,i,f⟩,_,u,v⟩
    obtain ⟨_,e,r,k⟩ := g.directed _ i _ u
    exact ⟨_,e,a _ _ r.2.1 r.1 r.2.2 f,d _ _ k.2.1 k.1 k.2.2 v⟩
  exact fun ⟨_,i,j,h⟩ => ⟨⟨_,i,j⟩,_,i,h⟩

end IU13B2.Dyadic.InternalTree.Loom
