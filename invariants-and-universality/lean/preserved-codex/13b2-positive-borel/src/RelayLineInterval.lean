import RelayLineBracket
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

theorem lexBetween.open_bits (V : ZFCModel.{0}) (l r : V.obj) :
    localOpen V (lexBetween V l r) := by
  rintro x _ ⟨⟨i,a,p,z,w⟩,⟨j,c,t,d,e⟩⟩
  obtain ⟨k,m,u,v⟩ := InternalTree.larger (V.laws.infinity.1.2 _ a) (V.laws.infinity.1.2 _ c)
  have i₀ := u _ (end_mem _ i)
  have j₀ := v _ (end_mem _ j)
  refine ⟨k,m,?_⟩
  intro y _ h
  exact ⟨⟨i,a,bits_trans p (InternalTree.shrink h (InternalTree.left m i₀)),z,(h _ i₀).mp w⟩,
    j,c,bits_trans (bits_symm (InternalTree.shrink h (InternalTree.left m j₀))) t,
    fun q => d ((h _ j₀).mpr q),e⟩

theorem lineModel.interval (h : lineModel V X b Y) (p : V.mem i Y) (_q : V.mem j Y) :
    localOpen V (fun x => V.mem (V.app b x) Y ∧ lexBetween V i j (V.app b x)) := by
  intro x a t
  have e : ∀ z, V.mem z (C V) → V.app b z = V.app b x → lexBetween V i j z := by
    intro z d r
    have c := t.2
    rw [←r] at c
    refine ⟨?_,h.1.below d c.2⟩
    rcases bit_compare (h.1.sub _ (h.sub _ p)) d with rfl|w|w
    · have l := c.1
      rw [h.fixed p] at l
      exact l.irrefl.elim
    · exact w
    exact (h.1.up d w c.1).elim
  obtain ⟨k,m,c⟩ := h.open_all.2.inter (h.1.saturate (lexBetween.open_bits V i j)) _ a ⟨t.1,e⟩
  refine ⟨_,m,?_⟩
  intro y d s
  obtain ⟨u,g⟩ := c _ d s
  exact ⟨u,g _ (h.1.sub _ (h.sub _ u)) (h.fixed u)⟩

def orderLineOpen (V : ZFCModel.{0}) (Y A : V.obj) :=
  V.sub A Y ∧ ∀ x, V.mem x A → ∃ l r, V.mem l Y ∧ V.mem r Y ∧ lexBetween V l r x ∧
    ∀ z, V.mem z Y → lexBetween V l r z → V.mem z A

def orderPlaneOpen (V : ZFCModel.{0}) (Y H A : V.obj) :=
  V.sub A H ∧ ∀ x y, V.atPair A x y → ∃ l r i j,
    V.mem l Y ∧ V.mem r Y ∧ V.mem i Y ∧ V.mem j Y ∧ lexBetween V l r x ∧ lexBetween V i j y ∧
    ∀ z w, V.mem z Y → V.mem w Y → lexBetween V l r z → lexBetween V i j w → V.atPair A z w

theorem lineModel.ordered_open (h : lineModel V X b Y) (a : orderLineOpen V Y A) :
    lineOpen V Y b A := by
  refine ⟨a.1,?_⟩
  intro x m p
  obtain ⟨_,_,i,j,t,w⟩ := a.2 _ p
  obtain ⟨k,e,f⟩ := h.interval i j _ m ⟨a.1 _ p,t⟩
  exact ⟨_,e,fun _ d q => w _ (f _ d q).1 (f _ d q).2⟩

theorem lineModel.plane_open (h : lineModel V X b Y) (u : V.Product Y Y H) (a : orderPlaneOpen V Y H A) :
    linePlaneOpen V H b A := by
  refine ⟨a.1,?_⟩
  intro x y m n p
  obtain ⟨_,_,_,_,i,j,t,w,s,f,g⟩ := a.2 _ _ p
  have r := (product_entry u _ _).mp (a.1 _ p)
  obtain ⟨_,e,v⟩ := h.interval i j _ m ⟨r.1,s⟩
  obtain ⟨_,d,z⟩ := h.interval t w _ n ⟨r.2,f⟩
  obtain ⟨k,k₀,l₁,l₂⟩ := InternalTree.larger e d
  refine ⟨_,k₀,?_⟩
  intro _ _ q q' o o'
  obtain ⟨j₁,w₁⟩ := v _ q (InternalTree.shrink o l₁)
  obtain ⟨j₂,w₂⟩ := z _ q' (InternalTree.shrink o' l₂)
  exact g _ _ j₁ j₂ w₁ w₂

end IU13B2.Dyadic.InternalTree.Loom
