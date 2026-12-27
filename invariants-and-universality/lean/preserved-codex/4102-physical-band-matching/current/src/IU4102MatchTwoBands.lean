import IU4102MatchBandService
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

def TwoBands (w a L W I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ V₀ V₁ V₂ V₃ D₀ D₁ D₂ : V) : Prop :=
  ∀ U₀ U₁, BandTests w i j c₀ V₁ U₀ → BandTests w i j c₁ V₃ U₁ →
    JointService w a L W I z o N k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ U₀ D₀ D₂ ∧
    JointService w a L W I z o N k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃ U₁ D₁ D₂ ∧
    MeetsByIndex w a L W V₀ V₁ U₀ D₀ D₂ ∧ MeetsByIndex w a L W V₂ V₃ U₁ D₁ D₂

theorem TripleWindows.twoBands (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (prod : StreamProduct w u v) (ad : AD w) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃) (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃) (tri : TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂) : TwoBands w a L W I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ V₀ V₁ V₂ V₃ D₀ D₁ D₂ := by
  intro U₀ U₁ t₀ t₁
  have fst := t₀.service H trees num bank chart ki ij ia pat.out₀ pat.mid₀
    tri.bothSides.1 tri.seed.left left
  have snd := t₁.service H trees num bank chart ki ij ia pat.out₁ pat.mid₁
    tri.bothSides.2 tri.seed.right right'
  have m := (chart.space _).mp tri.seed.in₂
  exact ⟨fst,snd,
    fst.fuse H trees num bank chart prod ad ((chart.space _).mp tri.seed.in₀)
      m tri.firstMiddle left.toFullTypedChart,
    snd.fuse H trees num bank chart prod ad ((chart.space _).mp tri.seed.in₁)
      m tri.secondMiddle right'.toFullTypedChart⟩

theorem OmissionTest.join (H : ZF V) (trees : AddressTrees w a L W)
    (zk : void k) (ka : k ∈ a)
    (test : OmissionTest w k V₀ G₀ U₀)
    (prior : MeetsByIndex w a L W V₀ V₁ U₀ D₀ D₂)
    (new' : MeetsByIndex w a L W V₀ V₁ T₀ D₀ D₂)
    (both' : ∀ x, Passes w Q x ↔ Passes w U₀ x ∧ Passes w T₀ x) :
    MeetsByIndex w a L W V₀ V₁ Q D₀ D₂ := by
  obtain ⟨r,X,_,_,pr,rx,_,mv,_⟩ := prior
  obtain ⟨_,back⟩ := mv.reverse H trees
  obtain ⟨s,Y,Z,gs,ps,sy,sz,⟨U,forward⟩,other⟩ := new'
  have base := ((test.2 r X rx).mp pr).move zk ka back
  exact ⟨s,Y,Z,gs,(both' s).mpr ⟨(test.2 s Y sy).mpr (base.move zk ka forward),ps⟩,
    sy,sz,⟨U,forward⟩,other⟩

end IU4102.Native
