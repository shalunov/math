import IU4102ObserverTriangle
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}

def ForcedVector (w θ F₀ t p q x k U : V) : Prop :=
  ∀ i, i ∈ U ↔ i ∈ θ ∧ ForcedBit w F₀ t p q x k i

def VectorOn (w θ F₀ t p q x k U : V) : Prop :=
  HoldsOn w x k (fun y => ∀ i, i ∈ U → ChartBit F₀ t p q y i) ∧ sub U θ

theorem forcedTriangle (H : ZF V) (hw : omega w)
    (ls : MapList X R a θ F₀) (gt : graph t (el X) (cls (el X) (meet R a)))
    (l : graph u₀ (RealStream w) (el X)) (r' : graph u₁ (RealStream w) (el X))
    (m : graph u₂ (RealStream w) (el X)) (x k i : V) :
    Triangle (ForcedBit w F₀ t u₀ u₂ x k i) (ForcedBit w F₀ t u₁ u₂ x k i)
      (ForcedBit w F₀ t u₀ u₁ x k i) := by
  have step {p q r : V → Prop} (imp : ∀ y, maps y w w → p y → q y → r y)
      (pos : HoldsOn w x k p) (pos' : HoldsOn w x k q) : HoldsOn w x k r := by
    obtain ⟨D,gD,read⟩ := pos.combine H hw pos'
    refine ⟨D,gD,?_⟩
    intro y gy eq ok
    obtain ⟨l',r''⟩ := read y gy eq ok
    exact imp y gy l' r''
  exact ⟨step (fun _ gy => (observerTriangle ls gt l r' m gy i).1),
    step (fun _ gy => (observerTriangle ls gt l r' m gy i).2.1),
    step (fun _ gy => (observerTriangle ls gt l r' m gy i).2.2)⟩

theorem vectorTriangle (H : ZF V) (hw : omega w)
    (ls : MapList X R a θ F₀) (gt : graph t (el X) (cls (el X) (meet R a)))
    (l : graph u₀ (RealStream w) (el X)) (r' : graph u₁ (RealStream w) (el X))
    (m : graph u₂ (RealStream w) (el X)) (x k U : V) :
    Triangle (VectorOn w θ F₀ t u₀ u₂ x k U) (VectorOn w θ F₀ t u₁ u₂ x k U)
      (VectorOn w θ F₀ t u₀ u₁ x k U) := by
  have step {p q r s b c : V} (imp : ∀ y, maps y w w → ∀ i, ChartBit F₀ t p q y i →
        ChartBit F₀ t r s y i → ChartBit F₀ t b c y i)
      (pos : VectorOn w θ F₀ t p q x k U) (pos' : VectorOn w θ F₀ t r s x k U) :
      VectorOn w θ F₀ t b c x k U := by
    obtain ⟨D,gD,read⟩ := pos.1.combine H hw pos'.1
    refine ⟨⟨D,gD,?_⟩,pos.2⟩
    intro y gy eq ok i iu
    obtain ⟨l',r''⟩ := read y gy eq ok
    exact imp y gy i (l' i iu) (r'' i iu)
  exact ⟨step (fun _ gy i => (observerTriangle ls gt l r' m gy i).1),
    step (fun _ gy i => (observerTriangle ls gt l r' m gy i).2.1),
    step (fun _ gy i => (observerTriangle ls gt l r' m gy i).2.2)⟩

def JointVectors (w θ F₀ t u₀ u₁ u₂ x k U₀ U₁ U₂ : V) : Prop :=
  ForcedVector w θ F₀ t u₀ u₂ x k U₀ ∧ ForcedVector w θ F₀ t u₁ u₂ x k U₁ ∧
  ForcedVector w θ F₀ t u₀ u₁ x k U₂ ∧ (∀ i, Triangle (i ∈ U₀) (i ∈ U₁) (i ∈ U₂)) ∧
  ∀ U, Triangle (VectorOn w θ F₀ t u₀ u₂ x k U) (VectorOn w θ F₀ t u₁ u₂ x k U)
      (VectorOn w θ F₀ t u₀ u₁ x k U)

theorem jointVectors (H : ZF V) (hw : omega w)
    (ls : MapList X R a θ F₀) (gt : graph t (el X) (cls (el X) (meet R a)))
    (l : graph u₀ (RealStream w) (el X)) (r' : graph u₁ (RealStream w) (el X))
    (m : graph u₂ (RealStream w) (el X)) (x k : V) :
    ∃ U₀ U₁ U₂, JointVectors w θ F₀ t u₀ u₁ u₂ x k U₀ U₁ U₂ := by
  obtain ⟨U₀,v₀⟩ := forcedSet H w θ F₀ t u₀ u₂ x k
  obtain ⟨U₁,v₁⟩ := forcedSet H w θ F₀ t u₁ u₂ x k
  obtain ⟨U₂,v₂⟩ := forcedSet H w θ F₀ t u₀ u₁ x k
  refine ⟨U₀,U₁,U₂,v₀,v₁,v₂,?_,vectorTriangle H hw ls gt l r' m x k⟩
  intro i
  have test := forcedTriangle H hw ls gt l r' m x k i
  rw [v₀ i,v₁ i,v₂ i]
  exact ⟨fun a b => ⟨a.1,test.1 a.2 b.2⟩,fun a b => ⟨a.1,test.2.1 a.2 b.2⟩,
    fun a b => ⟨a.1,test.2.2 a.2 b.2⟩⟩


end IU4102.Native
