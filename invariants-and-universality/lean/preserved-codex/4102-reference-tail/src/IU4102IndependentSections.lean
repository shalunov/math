import IU4102WireMatching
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


structure RichOver (w u v S' D x : V) : Prop where
  stream : maps x w w
  tests : ∃ A, RealTests w A ∧ GoodSection w S' A x ∧
    ∀ l, maps l w w → Passes w A l →
      ∃ B, RealTests w B ∧ ∀ r y, val u r l → val v r y → (Passes w B y ↔ Passes w D r)

theorem Splicer.richOver (H : ZF V) (hw : omega w) (ad : AD w)
    (mix : Splicer w u v S' g) (tests : RealTests w D) :
    ∃ T, RealTests w T ∧ ∀ x, maps x w w → Passes w T x → RichOver w u v S' D x := by
  obtain ⟨A,ga,sec'⟩ := mix.product.sections H hw ad tests
  obtain ⟨T,gt,good⟩ := mix.goodSections H hw ad ga
  exact ⟨T,gt,fun x gx px => ⟨gx,A,ga,good x gx px,sec'⟩⟩

theorem RichOver.simultaneous (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ad : AD w) (prod : StreamProduct w u v)
    (rich : RichOver w u v S' D x)
    (lh : maps h₀ w w) (li : inj h₀) (rh : maps h₁ w w) (ri : inj h₁)
    (apart : ApartRows h₀ h₁) (tests : RealTests w T) (gr₀ : maps r₀ w w) (dw : d₀ ∈ w)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) :
    ∃ r l y b, val u r l ∧ val v r y ∧ SameWord x l S' ∧ Passes w D r ∧
      maps b w w ∧ Passes w T b ∧ SameWord r₀ b d₀ ∧ AlignedDigits w I z o N k h₀ l b ∧ AlignedDigits w I z o N k h₁ y b := by
  obtain ⟨A,_,⟨U,tu,good⟩,read⟩ := rich.tests
  obtain ⟨M',ms⟩ := labelMask H w I z o N k h₀
  obtain ⟨_,mix⟩ := splicer H prod M'
  obtain ⟨V',tv,sec'⟩ := mix.goodSections H hw ad tests
  obtain ⟨m,c,gm,gc,pm,pc,eqc,ac⟩ := wireMatching H hw num bank ad lh li k tu tv gr₀ dw
  obtain ⟨l,gl,el'⟩ := fixedHead H rich.stream S' gm
  have join := (el' l).mpr rfl
  obtain ⟨B',tb,pass⟩ := read l gl (good m l gm pm join)
  obtain ⟨J,tj,both'⟩ := sec' c gc pc
  obtain ⟨y,d,gy,gd,py,pd,eqd,ay⟩ := wireMatching H hw num bank ad rh ri k tb tj gr₀ dw
  obtain ⟨b,gb,eb⟩ := fixedHead H gc M' gd
  have join' := (eb b).mpr rfl
  obtain ⟨r,rl,ry⟩ := prod.pair l y gl gy
  have eq : SameWord r₀ b d₀ := by
    intro n v nd
    by_cases nm : n ∈ M'
    · exact (eqc n v nd).trans (join'.head n v nm)
    exact (eqd n v nd).trans (join'.tail nm v).symm
  exact ⟨r,l,y,b,rl,ry,join.head,(pass r y rl ry).mp py,gb,both' d b gd pd join',eq,
    (ac.keep H num bank mask join).left ms join',ay.right num apart ms join'⟩

theorem AlignedDigits.trials (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (gh : maps h w w) (align : AlignedDigits w I z o N k h x b)
    (ms : rel N k m s) (ml : val h m l) (nw : n ∈ w) (v : V) :
    TrialDigit w I z o x s n v ↔ TrialDigit w I z o b l n v := by
  obtain ⟨ka,mw,_⟩ := bank.typeOf ms
  obtain ⟨i,pos⟩ := bank.position H hw num ka mw nw
  obtain ⟨j,_,key⟩ := firstNumber H hw num (typed gh ml).2 nw
  refine (pos.digit H hw num bank ms x v).trans
    ((align i j ⟨m,n,l,pos,ml,(key j).mpr rfl⟩ v).trans ⟨fun jv => ⟨j,(key j).mpr rfl,jv⟩,?_⟩)
  rintro ⟨t,lt,tv⟩
  exact (key t).mp lt ▸ tv

end IU4102.Native
