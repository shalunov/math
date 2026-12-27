import IU4102ReinstallEndpoints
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



theorem IndependentChart.sectionCoverage (H : ZF V) (hw : omega w) (ad : AD w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (off : OffRank w I z o N k S)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (ha : ord a) (ka : k ∈ a) (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ch : ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂)
    (rx : val u r x) (ry : val v r y) (rd : val p₄ r D₀) (rt : val p₅ r D₁)
    (sec : PairedSection w u v S D x y) : DirectCoverage w D p₄ p₅ u₀ u₁ := by
  obtain ⟨A,ga,step⟩ := sec
  obtain ⟨B,gb,rich⟩ := pair'.splice.richOver H hw ad ga
  obtain ⟨d,gd,pd⟩ := passRealTests H hw ad gb
  obtain ⟨R',hr⟩ := graphSpace H w w
  obtain ⟨Z',hz⟩ := sep H R' (fun b => ¬ EndpointLift w D p₄ p₅ u₀ u₁ b)
    (.imp (endpointLiftF 1 2 3 4 5 6 0) .bot) (push w (push D (push p₄ (push p₅ (push u₀ (fun _ => u₁))))))
    (by intro; simp only [sat,Not,endpointLiftS,push])
  rcases windowOrResidual H hw ad Z' with ⟨r₀,d₀,gr₀,dw,T,tests,no⟩|⟨T,tests,miss⟩
  · obtain ⟨q,y₀,y₁,b,q₀,q₁,_,pq,gb',pb,word,al,ar⟩ :=
      (rich d gd pd).simultaneous H hw num bank ad pair'.splice.product ch.labels.left.labels
        ch.labels.left.inject ch.labels.right.labels ch.labels.right.inject ch.labels.disjoint tests gr₀ dw mask
    obtain ⟨s,l,m,sl,sm,jl,jm,ps⟩ := step q y₀ y₁ q₀ q₁ pq
    obtain ⟨x₀,bx₀⟩ := total ch.left.chart gb'
    obtain ⟨x₁,bx₁⟩ := total ch.right.chart gb'
    have hit := pair'.reinstall H hw num bank chart off mask ha ka ch rx ry rd rt sl sm jl jm al ar bx₀ bx₁
    exact (((hz b).mp (no b gb' word pb)).2 ⟨s,x₀,x₁,(typed pair'.splice.product.fst sl).1,
      ps,bx₀,bx₁,hit⟩).elim
  exact ⟨T,tests,fun b gb' pb => Classical.byContradiction fun bad =>
    miss b gb' pb ((hz b).mpr ⟨(hr b).mpr gb',bad⟩)⟩

/-- A residual family of full-code backgrounds. Uniform over all choices
of a compatible middle, and over all label injections of the split row. -/
def CoversBackground (w a I z o X k p₄ p₅ D r : V) : Prop :=
  ∀ D₀ D₁, val p₄ r D₀ → val p₅ r D₁ →
  ∀ D₂ c₀ c₁ c₃ c₄ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂,
    ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ →
    DirectCoverage w D p₄ p₅ u₀ u₁

theorem IndependentChart.backgrounds (H : ZF V) (hw : omega w) (ad : AD w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (ha : ord a) (ka : k ∈ a) (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (tests : RealTests w D) :
    ∃ A, RealTests w A ∧ ∀ r, maps r w w → Passes w A r → CoversBackground w a I z o X k p₄ p₅ D r := by
  obtain ⟨S,off⟩ := offRank H num bank k
  have prod := pair'.splice.product
  obtain ⟨A,ga,sec⟩ := prod.pairedSections H hw ad S tests
  refine ⟨A,ga,?_⟩
  intro r gr pr D₀ D₁ rd rt D₂ c₀ c₁ c₃ c₄ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ ch
  obtain ⟨x,rx⟩ := total prod.fst gr
  obtain ⟨y,ry⟩ := total prod.snd gr
  exact pair'.sectionCoverage H hw ad num bank chart off mask ha ka ch rx ry rd rt (sec r x y rx ry pr)

end IU4102.Native
