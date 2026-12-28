import IU4102NativeTypedSections
import IU4102JointCompatibleWords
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

theorem LabelRead.equalRowAtSplit (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (ka : k ∈ a) (gh : maps h w w) (gy : maps y w w)
    (rd : RawAddressData w a D) (rt : RawAddressData w a T)
    (one : LabelRead w I z o k h D y) (two : LabelRead w I z o k h T y) :
    ∀ g, val D k g ↔ val T k g := by
  obtain ⟨p,kp⟩ := total rd.family ka
  obtain ⟨q,kq⟩ := total rt.family ka
  have eq : p = q := by
    apply graphValUnique H (rd.roster kp) (rt.roster kq)
    intro m x
    by_cases mw : m ∈ w
    · obtain ⟨l,ml⟩ := total (rd.roster kp) mw
      obtain ⟨r,mr⟩ := total (rt.roster kq) mw
      cases one.sameCell H hw num gh gy two mw ⟨p,kp,ml⟩ ⟨q,kq,mr⟩
      exact ⟨fun mx => (unique (rd.roster kp) ml mx) ▸ mr,
        fun mx => (unique (rt.roster kq) mr mx) ▸ ml⟩
    exact iff_of_false (fun h => mw (typed (rd.roster kp) h).1)
      (fun h => mw (typed (rt.roster kq) h).1)
  subst q
  exact fun f => ⟨fun kf => (unique rd.family kp kf) ▸ kq,fun kf => (unique rt.family kq kf) ▸ kp⟩

theorem FullSection.denseAtSplit (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (gh : maps h w w) (gf : maps f w w)
    (rd : D₀ ∈ X) (rm : D₂ ∈ X) (gx : maps x w w)
    (one : LabelRead w I z o k h D₀ x) (two : LabelRead w I z o k f D₂ x)
    (sec' : FullSection w I z o k h f V₀ V₁ D x) :
    DenseOverSplit w k V₀ V₁ D D₀ D₂ := by
  intro r Y Z d ry rz eq₀ eq₁ dw
  obtain ⟨s,Y',Z',gs,rs,ps,sy,sz,yh,zf⟩ :=
    sec' r Y Z d ry rz (one.transfer eq₀) (two.transfer eq₁) dw
  exact ⟨s,Y',Z',gs,rs,ps,sy,sz,
    one.equalRowAtSplit H hw num ka gh gx ((chart.space _).mp rd)
      ((chart.space _).mp (typed full.graphs.1 sy).2) yh,
    two.equalRowAtSplit H hw num ka gf gx ((chart.space _).mp rm)
      ((chart.space _).mp (typed full.graphs.2 sz).2) zf⟩

theorem TraceAt.onAnySplit (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a) (labels : TripleLabels w c₀ c₁ c₃ c₄ f₂ g₀ g₁ h₀ h₁) (left : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (right' : OpenTypedChart w a I z o N X k i j c₄ c₁ p₃ p₁ q₃ q₁ e₃ e₁ V₂ V₃)
    (gx : maps x w w) (seed : TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂)
    (hd : LabelRead w I z o k h₀ D₀ x) (ht : LabelRead w I z o k h₁ D₁ x)
    (hm : LabelRead w I z o k f₂ D₂ x)
    (hit : TraceAt w I z o k h₀ h₁ f₂ V₀ V₁ V₂ V₃ U₀ U₁ x) : OnSplit w k V₀ V₁ V₂ V₃ U₀ U₁ D₀ D₁ D₂ := by
  obtain ⟨r,s,Y₀,Y₁,Y₂,Y₃,gr,gs,pr,ps,a₀,a₂,a₁,a₃,l,h,l',h'⟩ := hit
  have b := (chart.space _).mp seed.in₂
  exact ⟨r,s,Y₀,Y₁,Y₂,Y₃,gr,gs,pr,ps,a₀,a₂,a₁,a₃,
    hd.equalRowAtSplit H hw num ka labels.left.labels gx ((chart.space _).mp seed.in₀)
      ((chart.space _).mp (typed left.graphs.1 a₀).2) l,
    ht.equalRowAtSplit H hw num ka labels.right.labels gx ((chart.space _).mp seed.in₁)
      ((chart.space _).mp (typed right'.graphs.1 a₁).2) h,
    hm.equalRowAtSplit H hw num ka labels.colours.first gx b
      ((chart.space _).mp (typed left.graphs.2 a₂).2) l',
    hm.equalRowAtSplit H hw num ka labels.colours.first gx b
      ((chart.space _).mp (typed right'.graphs.2 a₃).2) h'⟩

#print axioms FullSection.denseAtSplit
#print axioms TraceAt.onAnySplit
end IU4102.Native
