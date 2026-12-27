import IU4102IndependentChart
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


def ResidualHit (w t f p₀ p₁ : V) : Prop :=
  ∃ T, RealTests w T ∧ ∀ r, maps r w w → Passes w T r → PairHit t f p₀ p₁ r

structure ReferenceTail (w S p t f s D : V) : Prop where
  stream : maps s w w
  tests : RealTests w D
  reads : ∀ x y A B, Passes w D x → FixedHead w x S s y → val p x A → val p y B →
    Observed t f A B

theorem IndependentChart.reference (H : ZF V) (hw : omega w) (ad : AD w)
    (chart : PhysicalChart w a I z o N X p) (pair' : IndependentChart w X p u v S g p₀ p₁) (hits : ResidualHit w t f p₀ p₁) :
    ∃ s D, ReferenceTail w S p t f s D := by
  obtain ⟨T,gT,hit⟩ := hits
  have prod := pair'.splice.product
  obtain ⟨B,gB,section'⟩ := prod.swap.sections H hw ad gT
  obtain ⟨s,gs,ok⟩ := passRealTests H hw ad gB
  obtain ⟨D,gD,fiber⟩ := section' s gs ok
  refine ⟨s,D,gs,gD,?_⟩
  intro x y A C pass join xa yc
  obtain ⟨r,rx,rs⟩ := prod.pair x s (typed chart.fn xa).1 gs
  exact (hit r (typed prod.fst rx).1 ((fiber r x rs rx).mp pass)).read pair'.graphs
    ((pair'.fst r A).mpr ⟨x,rx,xa⟩) ((pair'.snd r C).mpr
      ⟨y,(pair'.splice.atPair rx rs).mpr join,yc⟩)

def GoodSection (w S D x : V) : Prop :=
  ∃ T, RealTests w T ∧ ∀ y z, maps y w w → Passes w T y → FixedHead w x S y z → Passes w D z

theorem Splicer.goodSections (H : ZF V) (hw : omega w) (ad : AD w)
    (mix : Splicer w u v S g) (tests : RealTests w D) :
    ∃ T, RealTests w T ∧ ∀ x, maps x w w → Passes w T x → GoodSection w S D x := by
  obtain ⟨U,gU,run⟩ := doubleTests H hw tests mix.openMap mix.openMap
  obtain ⟨T,gT,fibers⟩ := mix.product.sections H hw ad gU
  refine ⟨T,gT,?_⟩
  intro x gx ok
  obtain ⟨A,gA,sec'⟩ := fibers x gx ok
  refine ⟨A,gA,?_⟩
  intro y z gy pass join
  obtain ⟨r,rx,ry⟩ := mix.product.pair x y gx gy
  have rz := (mix.atPair rx ry).mpr join
  exact (run r z z rz rz ((sec' r y rx ry).mp pass)).1

structure ResidualPrefixes (w S I z o D T : V) : Prop where
  tests : RealTests w T
  point : ∀ x, maps x w w → Passes w T x → Passes w D x ∧ FreeColumns w I z o x ∧
    GoodSection w S D x

theorem IndependentChart.residual (H : ZF V) (hw : omega w) (ad : AD w)
    (num : PairNumbering w I z o) (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S g p₀ p₁) (hits : ResidualHit w t f p₀ p₁) :
    ∃ s D T, ReferenceTail w S p t f s D ∧ ResidualPrefixes w S I z o D T := by
  obtain ⟨s,D,ref'⟩ := pair'.reference H hw ad chart hits
  obtain ⟨A,gA,free⟩ := trialTests H hw num
  obtain ⟨B,gB,sec'⟩ := pair'.splice.goodSections H hw ad ref'.tests
  obtain ⟨T,gT,read⟩ := threeTests H hw ref'.tests gA gB
  refine ⟨s,D,T,ref',gT,?_⟩
  intro x gx pass
  obtain ⟨dx,ax,bx⟩ := (read x).mp pass
  exact ⟨dx,(free x gx).mp ax,sec' x gx bx⟩


end IU4102.Native
