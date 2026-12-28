import RelayGroundEvent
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

theorem event_not (h : eventCode V α₀) :
    eventCode V (fun G s => ¬ α₀ G s) := by
  obtain ⟨B,b,j⟩ := h
  refine ⟨fun P L s p => ¬ ∃ q, V.mem q P ∧ V.atPair L q p ∧ B P L s q,?_,?_⟩
  · intro P L p ι
    apply D.neg
    apply D.some
    exact D.both (D.atom V 0 (P+1))
      (D.both (D.atPair V (L+1) 0 (p+1)) (b (P+1) (L+1) 0 (fun i => ι i+1)))
  intro P L o s
  obtain ⟨k,r⟩ := j P L o s
  constructor
  · rintro _ _ a d l no ⟨_,m,t,w⟩
    exact no ⟨_,m,o.transitive _ _ _ m d a t l,w⟩
  intro G g
  constructor
  · intro n
    obtain ⟨X,e⟩ := V.cut P (push P (push L s)) (fun u => B (u 1) (u 2) (fun i => u (i+3)) (u 0))
      (b 1 2 0 (fun i => i+3))
    change ∀ x, V.mem x X ↔ V.mem x P ∧ B P L s x at e
    obtain ⟨_,m,c|c⟩ := g.ground X
    · exact (n ((r G g).mpr ⟨_,m,((e _).mp c).2⟩)).elim
    exact ⟨_,m,fun ⟨_,a,l,w⟩ => c _ ⟨a,g.valid _ m,l⟩ ((e _).mpr ⟨a,w⟩)⟩
  rintro ⟨_,m,n⟩ h
  obtain ⟨_,i,u⟩ := (r G g).mp h
  obtain ⟨_,d,l,t⟩ := g.directed _ m _ i
  exact n ⟨_,g.valid _ d,l.2.2,k _ _ t.2.1 t.1 t.2.2 u⟩

theorem event_ex {D : Set V.obj → (Nat → V.obj) → V.obj → Prop}
    (h : eventCode V (fun G s => D G (fun i => s (i+1)) (s 0))) :
    eventCode V (fun G s => ∃ x, D G s x) := by
  obtain ⟨B,b,j⟩ := h
  refine ⟨fun P L s p => ∃ x, B P L (push x s) p,?_,?_⟩
  · intro P L p ι
    apply ZFCModel.D.some
    apply (b (P+1) (L+1) (p+1) (fun | 0 => 0 | n+1 => ι n+1)).congr
    intro u
    have eq : u ∘ (fun | 0 => 0 | n+1 => ι n+1) = push (u 0) (fun n => u (ι n+1)) := by
      funext n; cases n <;> rfl
    rw [eq]
    rfl
  intro P L o s
  constructor
  · rintro _ _ a d l ⟨x,y⟩
    exact ⟨_,(j P L o (push x s)).1 _ _ a d l y⟩
  intro G g
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨_,i,k⟩ := (j P L o (push x s)).2 G g |>.mp h
    exact ⟨_,i,x,k⟩
  rintro ⟨_,m,x,k⟩
  exact ⟨x,((j P L o (push x s)).2 G g).mpr ⟨_,m,k⟩⟩

theorem event_all {D : Set V.obj → (Nat → V.obj) → V.obj → Prop}
    (h : eventCode V (fun G s => D G (fun i => s (i+1)) (s 0))) :
    eventCode V (fun G s => ∀ x, D G s x) :=
  event_change (event_not (event_ex (D := fun G s x => ¬ D G s x) (event_not h)))
    (fun _ _ => by simp)

theorem event_imp (h : eventCode V α₀) (k : eventCode V β₁) :
    eventCode V (fun G s => α₀ G s → β₁ G s) :=
  event_change (event_not (event_and h (event_not k))) (fun _ _ => by simp)

theorem event_iff (h : eventCode V α₀) (k : eventCode V β₁) :
    eventCode V (fun G s => α₀ G s ↔ β₁ G s) :=
  event_change (event_and (event_imp h k) (event_imp k h)) (fun _ _ => iff_iff_implies_and_implies.symm)

end IU13B2.Dyadic.InternalTree.Loom
