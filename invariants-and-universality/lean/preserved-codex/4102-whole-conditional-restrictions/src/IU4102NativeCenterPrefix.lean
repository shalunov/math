import IU4102NativeRebaseCore
import IU4102NativeMoveCommonPrefix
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

theorem TypedPair.withNewCommonPrefix
    (old : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ D₀ D₂)
    (first : ThroughRows k i j D₀ Y₀) (second : ThroughRows k i j D₂ Y₂)
    (pre : RawBelow Y₀ Y₂ k) :
    TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ Y₀ Y₂ := by
  obtain ⟨_,join,down,mid,cross,up,other⟩ := old
  have a₁ := first.link i (.inr (.inl rfl))
  have b₁ := second.link i (.inr (.inl rfl))
  have a₂ := first.link j (.inr (.inr rfl))
  have b₂ := second.link j (.inr (.inr rfl))
  refine ⟨pre,?_,?_,?_,?_,?_,?_⟩
  · intro m n eq v
    have h := join m n eq v
    simpa only [rel,first k (.inl rfl),second k (.inl rfl)] using h
  · exact fun m n l g h => (a₁ m l).symm.trans ((down _ _ _ g h).trans (a₁ n l))
  · exact fun m n l g h => (b₁ m l).symm.trans ((mid _ _ _ g h).trans (b₁ n l))
  · exact fun m n r b g h => (a₁ m r).symm.trans ((cross _ _ _ _ g h).trans (b₁ n b))
  · exact fun m n l g h => (a₂ m l).symm.trans ((up _ _ _ g h).trans (a₂ n l))
  exact fun m n l g h => (b₂ m l).symm.trans ((other _ _ _ g h).trans (b₂ n l))

theorem TripleCore.moveCenterToCommonPrefix (H : ZF V) (trees : AddressTrees w a L W)
    (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (tri : TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂)
    (raw₀ : RawAddressData w a Y₀) (raw₁ : RawAddressData w a Y₁)
    (rows₀ : ThroughRows k i j D₀ Y₀) (rows₁ : ThroughRows k i j D₁ Y₁)
    (pre : RawBelow Y₀ Y₁ k) (wx : val p x Z)
    (free : FreeColumns w I z o x) (fresh : RawBelow Z Y₀ k) :
    ∃ Y₂, TripleCore w a L W X B E I z o N k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ Y₀ Y₁ Y₂ ∧
      RawAfter a D₂ Y₂ k := by
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  obtain ⟨u,ud⟩ := chart.onto H hw num bank _ tri.seed.in₂
  obtain ⟨v,gv,get⟩ := fixedHead H (typed chart.fn wx).1 S' (typed chart.fn ud).1
  obtain ⟨Y₂,vy⟩ := total chart.fn gv
  obtain ⟨head',tail'⟩ := chart.splice H hw num bank mask (trees.height.1 _ ka) wx ud vy ((get _).mpr rfl)
  have midX := (typed chart.fn vy).2
  have mid := (chart.space _).mp midX
  have old := (chart.space _).mp tri.seed.in₂
  have ni : i ∉ k := fun ik => noSelfMem H k ((ordMember trees.height ka).1 i ik k (succMem ki))
  have nj : j ∉ k := fun jk => ni ((ordMember trees.height ka).1 j jk i (succMem ij))
  have keep : ThroughRows k i j D₂ Y₂ := by
    intro r active f
    by_cases ra : r ∈ a
    · apply tail' r ra _ f
      rcases active with rfl|rfl|rfl
      · exact noSelfMem H _
      · exact ni
      exact nj
    exact iff_of_false (fun h => ra (typed old.family h).1) (fun h => ra (typed mid.family h).1)
  have low₀ : RawBelow Y₀ Y₂ k := fun r rk f => (fresh _ rk _).symm.trans (head' _ rk _)
  have low₁ : RawBelow Y₁ Y₂ k := fun r rk f => (pre _ rk _).symm.trans (low₀ _ rk _)
  have l := tri.seed.left.withNewCommonPrefix rows₀ keep low₀
  have r' := tri.seed.right.withNewCommonPrefix rows₁ keep low₁
  have bits₁ := keep.link i (.inr (.inl rfl))
  have bits₂ := keep.link j (.inr (.inr rfl))
  have ex : BothExtensions w a L W i j c₀ c₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ Y₂ :=
    ⟨tri.bothSides.1.kept bits₁ bits₂,tri.bothSides.2.kept bits₁ bits₂⟩
  obtain ⟨J,dj⟩ := total data.family (typed chart.fn wx).2
  obtain ⟨J',yj⟩ := total data.family midX
  have dgm : ReadDiagrams w a L W P A G K M C E Q X B Z Y₂ J J' :=
    ⟨data.toFixedBank,hw,trees.height,lad,tw,dj,yj⟩
  have simple := chart.simple H data hw trees.height lad tw num bank wx free dj
  exact ⟨Y₂,⟨⟨(chart.space _).mpr raw₀,(chart.space _).mpr raw₁,midX,l,r',J',yj,
    fun r rk f rf => simple r (trees.height.1 _ ka _ rk) f ((dgm.commonRead H ka head' r rk f).mpr rf)⟩,ex,
    typedWindows H trees num bank chart mask pair' ka l.1 ki ij ia pat.out₀ pat.mid₀ raw₀ mid l ex.1,
    typedWindows H trees num bank chart mask pair' ka r'.1 ki ij ia pat.out₁ pat.mid₁ raw₁ mid r' ex.2⟩,tail'⟩

#print axioms TripleCore.moveCenterToCommonPrefix
end IU4102.Native
