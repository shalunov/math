import IU4102AllChartRead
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

theorem oppositeDistinct (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (gx : maps x w w) (lw : l ∈ w)
    (opp : OppositeDigits w I z o x m l)
    (fm : TrialCell w I z o x k m v) (fl : TrialCell w I z o x k l v) : False := by
  obtain ⟨n,u,d,nw,mu,ld,zu,nd⟩ := opp
  obtain ⟨r,lr,zr⟩ := (fl.zero nw).mp ((fm.zero nw).mpr ⟨u,mu,zu⟩)
  exact nd ((trialSingle H hw num gx lw nw lr ld) ▸ zr)

def AvoidNode (w B E k p q m n : V) : Prop :=
  ∀ x d, maps x w w → d ∈ w → ∃ y l, maps y w w ∧ l ∈ w ∧ SameWord x y d ∧ sub d l ∧
    ∀ t D D' J J', SameWord y t l → val p t D → val q t D' → val B D J → val B D' J' →
      ¬ SameNode E J J' k m n

theorem FixedDiagram.avoidNode (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (num : PairNumbering w I z o) (ka : k ∈ a)
    (l : SplitChart w I z o a D₀ k h₀ X u₀) (r' : SplitChart w I z o a D₁ k h₁ X u₁)
    (dj : val B D₀ J₀) (good : SimplePrefix E J₀ k) (seed : RawBelow D₀ D₁ k)
    (mb : val h₀ m b) (nd : val h₁ n d) (ne : b ≠ d) :
    AvoidNode w B E k u₀ u₁ m n := by
  intro x s gx sw
  have bw := (typed l.slots mb).2
  have dw := (typed r'.slots nd).2
  obtain ⟨y,gy,pre,opp⟩ := freshTrial H hw num gx sw bw dw ne
  obtain ⟨r,rw,read⟩ := trialOpen H hw opp
  obtain ⟨v,vw,sv,rv⟩ := jointLength H hw sw rw
  refine ⟨y,v,gy,vw,pre,sv,?_⟩
  intro t D D' J J' word td td' jd jd' node
  have old : ReadDiagrams w a L W P A G K M C E Q X B D₀ D J₀ J :=
    ⟨data.toFixedBank,hw,ha,lad,tw,dj,jd⟩
  have dgm : ReadDiagrams w a L W P A G K M C E Q X B D D' J J' :=
    ⟨data.toFixedBank,hw,ha,lad,tw,jd,jd'⟩
  have simple : SimplePrefix E J k := fun a' ak r br =>
    good a' ak r ((old.commonRead H ka (l.before H td) a' ak r).mpr br)
  have below := (l.before H td).symm.trans (seed.trans (r'.before H td'))
  obtain ⟨_,mw,nw⟩ := dgm.extent node
  obtain ⟨f,mf⟩ := dgm.lraw.cellAt ka mw
  obtain ⟨g,ng⟩ := dgm.swap.lraw.cellAt ka nw
  have eq := dgm.reflectCell H ka below simple node mf ng
  subst g
  exact oppositeDistinct H hw num (typed l.chart td).1 dw (read t (word.cut rv))
    ((l.atSlot ka td mb).mp mf) ((r'.atSlot ka td' nd).mp ng)


end IU4102.Native
