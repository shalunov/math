import IU4102FiniteWindow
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

theorem SplitChart.keeps (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (ka : k ∈ a)
    (ch : SplitChart w I z o a D k h X p) (dw : d ∈ w) (xd : val p x D) :
    ∃ r, r ∈ w ∧ ∀ y T, val p y T → SameWord x y r → KeepsWindow I z o k d D T := by
  obtain ⟨r,rw,bound⟩ := rowDepth H hw num ch.slots dw
  refine ⟨r,rw,?_⟩
  intro y T yt word
  refine ⟨fun _ ne => ch.away yt ne,?_⟩
  intro j m n u jd key
  obtain ⟨m',n',mw,nw,code⟩ := num.decode j ((omegaOrd H hw).1 d dw j jd)
  obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ code key
  obtain ⟨b,mb⟩ := total ch.slots mw
  have agree (t : V) : TrialDigit w I z o x b n' t ↔ TrialDigit w I z o y b n' t :=
    ⟨fun ⟨l,kl,lt⟩ => ⟨l,kl,(word l t (bound _ _ _ _ _ jd code mb kl)).mp lt⟩,
      fun ⟨l,kl,lt⟩ => ⟨l,kl,(word l t (bound _ _ _ _ _ jd code mb kl)).mpr lt⟩⟩
  obtain ⟨v,_,read⟩ := trialCell H hw num (typed ch.chart xd).1 k (typed ch.slots mb).2
  obtain ⟨v',_,read'⟩ := trialCell H hw num (typed ch.chart yt).1 k (typed ch.slots mb).2
  have l := (read v).mpr rfl
  have r' := (read' v').mpr rfl
  constructor
  · rintro ⟨a,ma,t⟩
    exact ⟨v',(ch.atSlot ka yt mb).mpr r',(TrialCell.sample nw ((ch.atSlot ka xd mb).mp ma)
      r' agree u t)⟩
  · rintro ⟨a,ma,t⟩
    exact ⟨v,(ch.atSlot ka xd mb).mpr l,(TrialCell.sample nw ((ch.atSlot ka yt mb).mp ma)
      l (fun b => (agree b).symm) u t)⟩

theorem ThreeCharts.window (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (num : PairNumbering w I z o) (ka : k ∈ a)
    (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂)
    (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f g₀ g₁ h₀ h₁ u₀ u₁ u₂) (dw : d ∈ w) :
    ∃ x r, maps x w w ∧ r ∈ w ∧ val u₀ x D₀ ∧ val u₁ x D₁ ∧ val u₂ x D₂ ∧
      ∀ y x₀ x₁ x₂, val u₀ y x₀ → val u₁ y x₁ → val u₂ y x₂ → SameWord x y r →
        KeepsWindow I z o k d D₀ x₀ ∧ KeepsWindow I z o k d D₁ x₁ ∧ KeepsWindow I z o k d D₂ x₂ := by
  obtain ⟨x,gx,l,r',m⟩ := ch.capture H data hw num ka seed
  obtain ⟨r₀,b₀,e₀⟩ := ch.left.keeps H hw num ka dw l
  obtain ⟨r₁,b₁,e₁⟩ := ch.right.keeps H hw num ka dw r'
  obtain ⟨r₂,b₂,e₂⟩ := ch.mid.keeps H hw num ka dw m
  obtain ⟨s,sw,a₀,a₁⟩ := jointLength H hw b₀ b₁
  obtain ⟨r,rw,sr,a₂⟩ := jointLength H hw sw b₂
  exact ⟨x,r,gx,rw,l,r',m,fun y x₀ x₁ x₂ ly ry my word =>
    ⟨e₀ y x₀ ly ((word.cut sr).cut a₀),e₁ y x₁ ry ((word.cut sr).cut a₁),
      e₂ y x₂ my (word.cut a₂)⟩⟩


end IU4102.Native
