import IU4102FiniteDisagreement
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


theorem missingLink (rd : RawAddressData w a D) (ia : i ∉ a) (m n : V) : ¬ LinkBit D i m n := by
  rintro ⟨_,⟨_,ig,_⟩,_⟩
  exact ia (typed rd.family ig).1

theorem PatternComparison.lastSeed (H : ZF V) (ha : ord a) (top : succ k a)
    (ki : succ k i) (ij : succ i j) (comp : PatternComparison w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (dx : D₀ ∈ X) (rd : RawAddressData w a D₀) (dj : val B D₀ J) (sp : SimplePrefix E J k) :
    ∃ D₂, TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₀ D₂ := by
  have ia : i ∉ a := fun h' => noSelfMem H a ((succEq H ki top) ▸ h')
  have ja : j ∉ a := fun h' => ia (ha.1 j h' i (succMem ij))
  have cb (c p : V) : ClassBits D₀ i c p := fun m n l _ _ =>
    iff_of_false (missingLink rd ia m l) (missingLink rd ia n l)
  have eb (p q e : V) : ExtraBits D₀ j p q e := fun m n l _ _ =>
    iff_of_false (missingLink rd ja m l) (missingLink rd ja n l)
  have pre : RawBelow D₀ D₀ k := fun _ _ _ => Iff.rfl
  obtain ⟨D₂,_,seed⟩ := comp.extend D₀ D₀ D₀
    ⟨dx,dx,dx,pre,pre,cb _ _,cb _ _,eb _ _ _,eb _ _ _,J,dj,sp⟩
  exact ⟨D₂,seed⟩

theorem FixedDiagram.finalSplit (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) (top : succ k a)
    (gt : graph t (el X) (cls (el X) (meet R a))) (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ls : MapList X R a θ F₀) (fi : val F₀ n f)
    (test : ∀ x, maps x w w → (Passes w S x ↔ FreeColumns w I z o x))
    (ki : succ k i) (ij : succ i j) (comp : PatternComparison w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (tests : RealTests w D) (miss : MissesThroughout w t f p₄ p₅ D) :
    ∃ D₀ D₁ D₂, TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂ ∧
      ∃ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ m₀ m₁ m₂,
      ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ ∧
      ThreeTestObstruction w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S p₄ p₅ m₀ m₁ m₂ f D priv₀ priv₁ ∧
      DirectCoverage w D p₄ p₅ u₀ u₁ ∧ ResidualMiss w t f u₀ u₁ ∧
      ¬ (ResidualHit w t f u₀ u₂ ∧ ResidualHit w t f u₁ u₂) ∧
      FiniteDisagreement w X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ t u₀ u₁ u₂ S p₄ p₅ f D priv₀ priv₁ := by
  obtain ⟨A',ga,rich⟩ := pair'.splice.richOver H hw ad tests
  obtain ⟨C',gc,free⟩ := trialTests H hw num
  obtain ⟨U,gu,read⟩ := intersectTests H hw ga gc
  obtain ⟨x,gx,px⟩ := passRealTests H hw ad gu
  obtain ⟨pa,pc⟩ := (read x).mp px
  obtain ⟨D₀,xd⟩ := total chart.fn gx
  have dx := (typed chart.fn xd).2
  obtain ⟨J,dj⟩ := total data.family dx
  have sp := chart.simple H data hw ha lad tw num bank xd ((free x gx).mp pc) dj
  have ka := ha.1 k (succMem top)
  obtain ⟨D₂,seed⟩ := comp.lastSeed H ha top ki ij dx ((chart.space D₀).mp dx) dj
    (fun i ik => sp i (ka i ik))
  obtain ⟨f₀,g₀,g₁,h₀,h₁,u₀,u₁,u₂,m₀,m₁,m₂,ch,obs⟩ :=
    comp.bounded H hw num bank chart mask ka pair' ls gt fi test seed tests miss
  have pre : RawBelow D₀ D₀ k := fun _ _ _ => Iff.rfl
  have cov := pair'.lastCoverage H hw num bank chart mask ha top ad ch xd pre pre (rich x gx pa)
  have mm := cov.transfer ⟨ch.left.chart,ch.right.chart⟩ miss
  exact ⟨D₀,D₀,D₂,seed,f₀,g₀,g₁,h₀,h₁,u₀,u₁,u₂,m₀,m₁,m₂,ch,obs,cov,mm,
    noJointAgreement H hw ad ch gt (ls.2 n f fi) mm,obs.finiteFailure ch gt (ls.2 n f fi) cov⟩

end IU4102.Native
