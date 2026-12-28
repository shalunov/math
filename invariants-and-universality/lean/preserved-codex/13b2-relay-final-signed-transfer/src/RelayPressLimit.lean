import RelayPressSigned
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

open IU13B1.Reflection

def clubTail (V : ZFCModel.{0}) (W : V.obj → Prop) :=
  ∃ b, V.mem b V.omegaTwo ∧ ∀ i, V.mem i V.omegaTwo → V.mem b i → W i

def oftenAt (V : ZFCModel.{0}) (X : V.obj) (W : V.obj → Prop) :=
  ∀ b, V.mem b V.omegaTwo → ∃ i, V.mem i X ∧ V.mem b i ∧ W i

theorem clubTail.join {W J : V.obj → Prop} (w : clubTail V W) (p : clubTail V J) :
    clubTail V (fun i => W i ∧ J i) := by
  obtain ⟨a,i,h⟩ := w
  obtain ⟨b,j,k⟩ := p
  obtain ⟨c,g,x,y⟩ := reach i j
  refine ⟨_,g,?_⟩
  intro z s l
  have f := V.laws.omegaTwo_spec.1.1.2.1 _ s _ l
  exact ⟨h _ s (f _ x),k _ s (f _ y)⟩

theorem clubTail.often {W : V.obj → Prop} (w : clubTail V W)
    (u : Bank13B2.unbounded V X) (v : V.sub X V.omegaTwo) : oftenAt V X W := by
  obtain ⟨a,i,h⟩ := w
  intro b j
  obtain ⟨c,g,x,y⟩ := reach i j
  obtain ⟨d,s,l⟩ := u _ g
  have f := V.laws.omegaTwo_spec.1.1.2.1 _ (v _ s) _ l
  exact ⟨_,s,f _ y,h _ (v _ s) (f _ x)⟩

variable {sys : System V P L T D₀ φ ψ}
    {M₁ : Presentation (internalOrder sys.iter.orderOn)} {g₁ : Generic (internalOrder sys.iter.orderOn) G}
    {D₁ : (extension M₁ g₁).obj}

theorem ActualRows.soon (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V)
    {x : (extension M₁ g₁).obj} (p : (extension M₁ g₁).mem x (C (extension M₁ g₁))) :
    let E := extension M₁ g₁
    clubTail E (fun i => E.mem x (E.app D₁ i)) := by
  obtain ⟨a,i,_,l⟩ := t.eventual hc p
  exact ⟨a,i,l⟩

theorem ActualRows.limit (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V)
    {π z a b x y X : (extension M₁ g₁).obj}
    (u : Bank13B2.unbounded (extension M₁ g₁) X)
    (v : (extension M₁ g₁).sub X (extension M₁ g₁).omegaTwo)
    (p : (extension M₁ g₁).mem x (C (extension M₁ g₁)))
    (q : (extension M₁ g₁).mem y (C (extension M₁ g₁))) :
    let E := extension M₁ g₁
    possibleDiagram E l π z a b x y β ↔ oftenAt E X (fun i =>
      E.mem x (E.app D₁ i) ∧ E.mem y (E.app D₁ i) ∧ signedAmong E (E.app D₁ i) l π z a b x y β) := by
  intro E
  constructor
  · intro h
    have tail := (t.soon hc p).join (t.soon hc q)
    apply clubTail.often _ u v
    rcases h with m|⟨n,r,D,P,L,B,c,H,i,s,m,g⟩
    · obtain ⟨k,j,d⟩ := tail
      exact ⟨k,j,fun _ e b => ⟨(d _ e b).1,(d _ e b).2,.inl m⟩⟩
    obtain ⟨k,j,d⟩ := (((tail.join (t.soon hc m.diagram.real)).join
      (t.soon hc m.diagram.column.1)).join (t.soon hc m.diagram.values.code)).join (t.soon hc m.chart.1.1)
    refine ⟨_,j,?_⟩
    intro a h l
    obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := d _ h l
    exact ⟨a,b,.inr ⟨n,_,_,_,_,_,_,_,_,_,c,d,e,f,m,g⟩⟩
  intro h
  obtain ⟨_,b,_,_,_,m⟩ := h _ E.laws.omegaTwo_spec.2.1
  exact signedAmong.full.mp (m.mono (fun _ h => t.rows.contains (v _ b) h))

end IU13B2.Dyadic.InternalTree.Loom
