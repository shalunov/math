import IU4102ClassLinks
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



/-- At j the representatives of the extra classes are fully free.
Only their copies on the two-sided singleton members are forced. -/
theorem CopiesAt.fibreTrials (H : ZF V) (hw : omega w)
    (ch : CopiesAt w a D j f e r Y) (jl : succ j l)
    (cl : ClassLabels w a L W j e priv₀) (rep : Representatives w a L W j e r)
    (tr : FibreTrials w a L W j l r D) : FibreTrials w a L W j l r Y := by
  intro s b d h g sw bw dw gh gg
  obtain ⟨m,t,mw,mb,sib,tm,down,up⟩ := tr s b d h g sw bw dw gh gg
  have lj : l ≠ j := by intro eq; subst l; exact noSelfMem H j (succMem jl)
  exact ⟨m,t,mw,mb,sib,tm,fun n v nd nv =>
    (ch.representative cl rep tm ((omegaOrd H hw).1 d dw n nd)).symm.trans (down n v nd nv),
    fun la n v nd nv => (ch.elsewhere lj n m).symm.trans (up la n v nd nv)⟩

/-- U is the auxiliary endpoint just before installing the extra rank.
Y is the actual endpoint. Its i-bits coincide with those of U. -/
structure PreparedSide (w a L W k i j l c p q e D U Y : V) : Prop where
  raw : RawAddressData w a Y
  pre : RawBelow D Y k
  bits : ClassBits Y i c p
  extra : ExtraBits Y j p q e
  trials : RichSide w a L W i j p q U
  lower : ∀ m n, LinkBit U i m n ↔ LinkBit Y i m n
  upper : ∃ r, Representatives w a L W j e r ∧ (j ∈ a → FibreTrials w a L W j l r Y)
  copies : ∃ r t f, Representatives w a L W i p r ∧ Representatives w a L W j e t ∧
    (∀ u m, val f u m ↔ ∃ b, val q u b ∧ val r b m) ∧
    CopiesAt w a D i c p r U ∧ CopiesAt w a U j f e t Y

theorem FibreTrials.afterCopy (H : ZF V) (ha : ord a) (ja : j ∈ a) (ij : succ i j) (jl : succ j l)
    (ch : CopiesAt w a D i c p r U)
    (tr : FibreTrials w a L W j l f D) : FibreTrials w a L W j l f U := by
  have ji : j ≠ i := by intro eq; subst i; exact noSelfMem H j (succMem ij)
  have li : l ≠ i := by
    intro eq
    subst l
    exact noSelfMem H j ((ordMember ha ja).1 i (succMem ij) j (succMem jl))
  intro s b d h g sw bw dw gh gg
  obtain ⟨m,t,mw,mb,sib,tm,down,up⟩ := tr s b d h g sw bw dw gh gg
  exact ⟨m,t,mw,mb,sib,tm,fun n v nd nv =>
    (ch.elsewhere ji m n).symm.trans (down n v nd nv),
    fun la n v nd nv => (ch.elsewhere li n m).symm.trans (up la n v nd nv)⟩

theorem PairSide.prepared (H : ZF V) (ad : AD w) (num : PairNumbering w I z o)
    (trees : AddressTrees w a L W) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ki : succ k i) (ij : succ i j) (jl : succ j l) (ia : i ∈ a)
    (side : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀) :
    ∃ T, RealTests w T ∧ ∀ x D Z, val p x D → Passes w T x → Z ∈ X → RawAfter a D Z k →
      ∃ U Y, PreparedSide w a L W k i j l c₃ p₂ q₂ e₂ Z U Y := by
  have hw := trees.nats
  have ha := trees.height
  obtain ⟨r,rp⟩ := side.classes.representatives H ad trees
  obtain ⟨f,fi,desc⟩ := rp.shared H side.sharedClasses
  obtain ⟨t,tp⟩ := side.extra.representatives H ad trees
  obtain ⟨A,ga,first⟩ := fibreTrials H ad num trees bank chart ki ij ia fi
  have second : ∃ B, RealTests w B ∧ ∀ x D Z, val p x D → Passes w B x → RawAfter a D Z k →
      j ∈ a → FibreTrials w a L W j l t Z := by
    by_cases ja : j ∈ a
    · obtain ⟨B,gb,run⟩ := fibreTrials H ad num trees bank chart ij jl ja tp.1
      refine ⟨B,gb,?_⟩
      intro x D Z xd px post _
      refine run x D Z xd px ?_
      intro u ua ui
      exact post u ua (fun uk => ui ((ki u).mpr (.inl uk)))
    exact ⟨A,ga,fun _ _ _ _ _ _ h' => (ja h').elim⟩
  obtain ⟨B,gb,run⟩ := second
  obtain ⟨T,gt,get⟩ := intersectTests H hw ga gb
  refine ⟨T,gt,?_⟩
  intro x D Z xd pass zx post
  obtain ⟨pa,pb⟩ := (get x).mp pass
  obtain ⟨U,cu⟩ := copyAt H ((chart.space Z).mp zx) ki c₃ p₂ r
  obtain ⟨Y,cy⟩ := copyAt H cu.1 ij f e₂ t
  have low : i ≠ j := by intro eq; subst j; exact noSelfMem H i (succMem ij)
  have pre : RawBelow Z Y k := by
    intro u uk v
    have ui := (ki u).mpr (.inl uk)
    have uj := (ij u).mpr (.inl ui)
    have ni : u ≠ i := by intro eq; subst u; exact noSelfMem H i ui
    have nj : u ≠ j := by intro eq; subst u; exact noSelfMem H j uj
    exact (cu.2.1 u ni v).trans (cy.2.1 u nj v)
  refine ⟨U,Y,cy.1,pre,?_,cy.extra side rp fi desc,
    cu.trials H hw ij side rp fi desc (first x D Z xd pa post),cy.elsewhere low,⟨t,tp,?_⟩,
    r,t,f,rp,tp,desc,cu,cy⟩
  · intro m n b group' sh
    exact (cy.elsewhere low m b).symm.trans
      ((cu.classes side.classes side.common.labels m n b group' sh).trans (cy.elsewhere low n b))
  intro ja
  exact cy.fibreTrials H hw jl side.extra tp ((run x D Z xd pb post ja).afterCopy H ha ja ij jl cu)

end IU4102.Native
