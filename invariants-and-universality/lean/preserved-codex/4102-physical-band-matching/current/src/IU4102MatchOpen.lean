import IU4102MatchDomain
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
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}

variable {P' : V}

structure OpenTypedChart (w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ : V) : Prop extends
    FullTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ where
  keep : ∀ s Y Z r Y' Z' d, val V₀ s Y → val V₁ s Z → val V₀ r Y' → val V₁ r Z' →
    d ∈ w → SameWord s r d → Near w I z o N d Y Y' ∧ Near w I z o N d Z Z'
  reopen : ∀ s Y Z Y' Z' d, val V₀ s Y → val V₁ s Z → Y' ∈ X → Z' ∈ X →
    TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Y' Z' → d ∈ w → Near w I z o N d Y Y' → Near w I z o N d Z Z' →
    ∃ r, maps r w w ∧ SameWord s r d ∧ val V₀ r Y' ∧ val V₁ r Z'

set_option maxHeartbeats 1300000 in
theorem IndependentChart.fullTyped (H : ZF V) (hw : omega w) (ha : ord a)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (in₀ : D₀ ∈ X) (in₁ : D₁ ∈ X) (seed : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₁) :
    ∃ V₀ V₁, OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ := by
  obtain ⟨P,domain⟩ := typedDomain H w X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ p₄ p₅
  obtain ⟨y,yd,yt⟩ := (pair'.coverage H hw num bank chart mask (ha.1 _ ka) _ _).mpr
    ⟨in₀,in₁,seed.1⟩
  have live : y ∈ P :=
    (domain _).mpr ⟨(typed pair'.graphs.1 yd).1,_,_,yd,yt,in₀,in₁,seed⟩
  obtain ⟨f,gf,read,fix⟩ := greedyMap H hw P
  obtain ⟨V₀,V₁,project⟩ := projectChart H pair'.graphs gf
  have same : ∀ s Y Z r Y' Z' d, val V₀ s Y → val V₁ s Z → val V₀ r Y' → val V₁ r Z' →
      d ∈ w → SameWord s r d → Near w I z o N d Y Y' ∧ Near w I z o N d Z Z' := by
    intro s Y Z r Y' Z' d sy sz ry rz dw sr
    obtain ⟨t,st⟩ := total gf (typed project.chart.1 sy).1
    obtain ⟨u,ru⟩ := total gf (typed project.chart.1 ry).1
    have word := ((read _ _).mp st).2.causal H hw (typed gf st).1 ((read _ _).mp ru).2 dw sr
    exact pair'.nearPair H hw num bank chart ((project.fst _ _ _ st).mp sy)
      ((project.snd _ _ _ st).mp sz) ((project.fst _ _ _ ru).mp ry)
      ((project.snd _ _ _ ru).mp rz) dw word
  refine ⟨V₀,V₁,⟨project.chart,?_,?_⟩,same,?_⟩
  · intro s Y Z sy sz d dw
    exact ⟨d,dw,fun _ _ _ ry rz => same _ _ _ _ _ _ _ ry rz sy sz dw⟩
  · intro A B
    constructor
    · rintro ⟨s,sa,sb⟩
      obtain ⟨t,st⟩ := total gf (typed project.chart.1 sa).1
      have run := ((read _ _).mp st).2
      have tp := domain.closed H hw ha num bank chart mask pair' ka ki ij wing mid run.1
        (run.approx H hw (fun _ z => ((domain _).mp z).1) ⟨y,live⟩)
      obtain ⟨_,_,_,tl,tr,ok⟩ := (domain _).mp tp
      cases unique pair'.graphs.1 tl ((project.fst _ _ _ st).mp sa)
      cases unique pair'.graphs.2 tr ((project.snd _ _ _ st).mp sb)
      exact ok
    rintro ⟨ax,bx,ab⟩
    obtain ⟨r,ra,rb⟩ := (pair'.coverage H hw num bank chart mask (ha.1 _ ka) _ _).mpr
      ⟨ax,bx,ab.1⟩
    have gr := (typed pair'.graphs.1 ra).1
    have rr := fix _ gr ((domain _).mpr ⟨gr,A,B,ra,rb,ax,bx,ab⟩)
    exact ⟨r,(project.fst _ _ _ rr).mpr ra,(project.snd _ _ _ rr).mpr rb⟩
  intro s Y Z Y' Z' d sy sz yx zx ok dw ynear znear
  obtain ⟨t,st⟩ := total gf (typed project.chart.1 sy).1
  obtain ⟨t',gt',tt',ty',tz'⟩ := pair'.reopen H hw num bank chart mask (ha.1 _ ka)
    ((project.fst _ _ _ st).mp sy) ((project.snd _ _ _ st).mp sz)
    yx zx ok.1 dw ynear znear
  have member := (domain _).mpr ⟨gt',_,_,ty',tz',yx,zx,ok⟩
  obtain ⟨r,gr,sr,run⟩ := ((read _ _).mp st).2.follow H hw (typed gf st).1 gt' member dw tt'
  have rt := (read _ _).mpr ⟨gr,run⟩
  exact ⟨r,gr,sr,(project.fst _ _ _ rt).mpr ty',(project.snd _ _ _ rt).mpr tz'⟩


end IU4102.Native
