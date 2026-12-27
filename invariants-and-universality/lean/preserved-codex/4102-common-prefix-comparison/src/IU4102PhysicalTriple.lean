import IU4102PhysicalWindow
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

theorem SplitChart.physical (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (num : PairNumbering w I z o) (obs : RawObservations w a X O Z N z₀ i₁ i₂ i₃)
    (ka : k ∈ a)
    (ch : SplitChart w I z o a D k h X p) (xd : val p x D) (hh : history w H₀) :
    ∃ r, r ∈ w ∧ ∀ y T, val p y T → SameWord x y r → MatchesRead O H₀ D T := by
  obtain ⟨b,bw,gh⟩ := hh
  obtain ⟨d,dw,bound⟩ := observationBound H hw num obs k bw gh
  obtain ⟨r,rw,read⟩ := ch.keeps H hw num ka dw xd
  refine ⟨r,rw,?_⟩
  intro y T yt word
  have dx := (typed ch.chart xd).2
  have tx := (typed ch.chart yt).2
  exact (read y T yt word).physical obs ch.base ((data.raw T).mp tx) dx tx gh bound

def PhysicalWindow (w O u₀ u₁ u₂ D₀ D₁ D₂ H₀ H₁ H₂ x r : V) : Prop :=
  maps x w w ∧ r ∈ w ∧ val u₀ x D₀ ∧ val u₁ x D₁ ∧ val u₂ x D₂ ∧
  ∀ y x₀ x₁ x₂, val u₀ y x₀ → val u₁ y x₁ → val u₂ y x₂ → SameWord x y r →
    MatchesRead O H₀ D₀ x₀ ∧ MatchesRead O H₁ D₁ x₁ ∧ MatchesRead O H₂ D₂ x₂

theorem ThreeCharts.physical (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (num : PairNumbering w I z o) (obs : RawObservations w a X O Z N z₀ i₁ i₂ i₃)
    (ka : k ∈ a)
    (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂)
    (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f g₀ g₁ h₀ h₁ u₀ u₁ u₂)
    (hh₀ : history w H₀) (hh₁ : history w H₁) (hh₂ : history w H₂) :
    ∃ x r, PhysicalWindow w O u₀ u₁ u₂ D₀ D₁ D₂ H₀ H₁ H₂ x r := by
  obtain ⟨x,gx,l,r',m⟩ := ch.capture H data hw num ka seed
  obtain ⟨r₀,b₀,e₀⟩ := ch.left.physical H data hw num obs ka l hh₀
  obtain ⟨r₁,b₁,e₁⟩ := ch.right.physical H data hw num obs ka r' hh₁
  obtain ⟨r₂,b₂,e₂⟩ := ch.mid.physical H data hw num obs ka m hh₂
  obtain ⟨s,sw,a₀,a₁⟩ := jointLength H hw b₀ b₁
  obtain ⟨r,rw,sr,a₂⟩ := jointLength H hw sw b₂
  exact ⟨x,r,gx,rw,l,r',m,fun y x₀ x₁ x₂ ly ry my word =>
    ⟨e₀ y x₀ ly ((word.cut sr).cut a₀),e₁ y x₁ ry ((word.cut sr).cut a₁),
      e₂ y x₂ my (word.cut a₂)⟩⟩

theorem threeTests (H : ZF V) (hw : omega w) (a' : RealTests w D₀)
    (b' : RealTests w D₁) (c' : RealTests w D₂) :
    ∃ T, RealTests w T ∧ ∀ x, Passes w T x ↔ Passes w D₀ x ∧ Passes w D₁ x ∧ Passes w D₂ x := by
  obtain ⟨B,gB,eB⟩ := intersectTests H hw b' c'
  obtain ⟨A,gA,eA⟩ := intersectTests H hw a' gB
  exact ⟨A,gA,fun x => (eA x).trans (and_congr Iff.rfl (eB x))⟩


end IU4102.Native
