import IU4102InternalTests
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

theorem observedJoin (gt : graph t (el X) (cls (el X) (meet R a)))
    (gf : fam f (cls (el X) (meet R a))) (first : Observed t f x z) (second : Observed t f y z) :
    Observed t f x y := by
  obtain ⟨A,B,v,xa,zb,av,bv⟩ := first
  obtain ⟨C,D,u,yc,zd,cu,du⟩ := second
  have e' := unique gt zd zb
  subst D
  exact ⟨A,C,v,xa,yc,av,(unique gf du bv) ▸ cu⟩

theorem observedFlip (obs : Observed t f x y) : Observed t f y x := by
  obtain ⟨A,B,v,xa,yb,av,bv⟩ := obs
  exact ⟨B,A,v,yb,xa,bv,av⟩

theorem chartBitRead (ls : MapList X R a θ F₀) (ch : RawChart w X p q)
    (xu : val p x u) (xv : val q x v) (fi : val F₀ i f) :
    ChartBit F₀ t p q x i ↔ Observed t f u v := by
  refine ⟨?_,fun ok => ⟨f,u,v,fi,xu,xv,ok⟩⟩
  rintro ⟨f',u',v',fi',xu',xv',ok⟩
  have ef := unique ls.1 fi' fi
  have eu := unique ch.1 xu' xu
  have ev := unique ch.2 xv' xv
  subst f'; subst u'; subst v'
  exact ok

def Triangle (p q r : Prop) : Prop :=
  (p → q → r) ∧ (p → r → q) ∧ (q → r → p)

def ObserverTriangle (F₀ t u₀ u₁ u₂ x : V) : Prop :=
  ∀ i, Triangle (ChartBit F₀ t u₀ u₂ x i) (ChartBit F₀ t u₁ u₂ x i) (ChartBit F₀ t u₀ u₁ x i)

theorem observerTriangle (ls : MapList X R a θ F₀) (gt : graph t (el X) (cls (el X) (meet R a)))
    (l : graph u₀ (RealStream w) (el X)) (r' : graph u₁ (RealStream w) (el X))
    (m : graph u₂ (RealStream w) (el X)) (gx : maps x w w) :
    ObserverTriangle F₀ t u₀ u₁ u₂ x := by
  obtain ⟨a₀,xa⟩ := total l gx
  obtain ⟨a₁,xb⟩ := total r' gx
  obtain ⟨a₂,xc⟩ := total m gx
  intro i
  by_cases it : i ∈ θ
  · obtain ⟨f,fi⟩ := total ls.1 it
    have gf := ls.2 i f fi
    unfold Triangle
    rw [chartBitRead ls ⟨l,m⟩ xa xc fi,chartBitRead ls ⟨r',m⟩ xb xc fi,
      chartBitRead ls ⟨l,r'⟩ xa xb fi]
    exact ⟨observedJoin gt gf,
      fun ac ab => observedJoin gt gf (observedFlip ab) (observedFlip ac),
      fun bc ab => observedJoin gt gf ab (observedFlip bc)⟩
  have no {p q : V} (bit : ChartBit F₀ t p q x i) : False := by
    obtain ⟨_,_,_,fi,_⟩ := bit
    exact it (typed ls.1 fi).1
  exact ⟨fun h => (no h).elim,fun h => (no h).elim,fun h => (no h).elim⟩

def ReindexTriangle (w a L W t f x y z : V) : Prop :=
  ∀ x₀ z₀ y₁ z₁ x₂ y₂, Reindexed w a L W x x₀ → Reindexed w a L W z z₀ →
    Reindexed w a L W y y₁ → Reindexed w a L W z z₁ →
    Reindexed w a L W x x₂ → Reindexed w a L W y y₂ →
    Triangle (Observed t f x₀ z₀) (Observed t f y₁ z₁) (Observed t f x₂ y₂)

theorem FixedDiagram.reindexTriangle (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (gt : graph t (el X) (cls (el X) (meet R a))) (rt : ∀ x D, val t x D → rawClass X R a x D)
    (gf : fam f (cls (el X) (meet R a))) (x y z : V) :
    ReindexTriangle w a L W t f x y z := by
  intro x₀ z₀ y₁ z₁ x₂ y₂ xx xz yy yz xx' yy'
  unfold Triangle
  rw [← data.observedReindexed H hw ha lad tw gt rt xx xz,
    ← data.observedReindexed H hw ha lad tw gt rt yy yz,
    ← data.observedReindexed H hw ha lad tw gt rt xx' yy']
  exact ⟨observedJoin gt gf,
    fun ac ab => observedJoin gt gf (observedFlip ab) (observedFlip ac),
    fun bc ab => observedJoin gt gf ab (observedFlip bc)⟩


end IU4102.Native
