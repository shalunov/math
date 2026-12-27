import IU4102IncidentBackground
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



def IncompatibleSections (w a L W I z o X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ t f : V) : Prop :=
  ∀ V₀ V₁ V₂ V₃, SingletonWing w a L W I z o X k c₃ c₀ D₀ D₂ V₀ V₁ →
    SingletonWing w a L W I z o X k c₄ c₁ D₁ D₂ V₂ V₃ →
    ¬ (ResidualHit w t f V₀ V₁ ∧ ResidualHit w t f V₂ V₃)

theorem ReachesOnSections.incompatible (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (gt : graph t (el X) (cls (el X) (meet R a))) (rt : ∀ x D, val t x D → rawClass X R a x D)
    (gf : fam f (cls (el X) (meet R a))) (tests : RealTests w D)
    (miss : MissesThroughout w t f p₄ p₅ D)
    (reached : ReachesOnSections w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ t u₀ u₁ u₂ S p₄ p₅ f D) :
    IncompatibleSections w a L W I z o X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ t f := by
  rintro V₀ V₁ V₂ V₃ L' R' ⟨⟨U₀,g₀,yes₀⟩,⟨U₁,g₁,yes₁⟩⟩
  obtain ⟨z',zw,zz⟩ := hw.1.1
  have hs : history w z' := ⟨z',zw,emptyHistory zz w⟩
  obtain ⟨x,d,win,run⟩ := reached V₀ V₁ V₂ V₃ L' R' z' z' z' hs hs hs
  obtain ⟨_,x₀,x₁,x₂,_,_,_,_,_,_,_,_,_,_,_,_,hit⟩ :=
    run U₀ U₁ D g₀ g₁ tests x d win.1 win.2.1 (SameWord.refl x d) (fun _ h' => h')
  exact (data.reindexTriangle H hw ha lad tw gt rt gf x₀ x₁ x₂).incompatible
    L'.graphs R'.graphs yes₀ yes₁ miss hit

/-- U₀ tests the entire pair of endpoint streams. U₁ tests the entire
unmerged middle input. Subsequent adjacent tests range over separate
split-row charts on the backgrounds constructed here. -/
def IncidentSections (w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    p₄ p₅ f D p : V) : Prop :=
  ∀ U₀ U₁, RealTests w U₀ → RealTests w U₁ →
    ∃ r b D₀ D₁ Z D₂, maps r w w ∧ maps b w w ∧ Passes w U₀ r ∧ Passes w U₁ b ∧
      Passes w D r ∧ val p₄ r D₀ ∧ val p₅ r D₁ ∧ (∃ Y, val p b Y ∧ RawAfter a Y Z k) ∧
      MiddleRealization w a k c₂ D₀ D₁ Z i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂ ∧
      TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂ ∧
      BothExtensions w a L W i j c₀ c₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂ ∧
      ∃ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ m₀ m₁ m₂,
      ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ ∧
      ThreeTestObstruction w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S p₄ p₅ m₀ m₁ m₂ f D False False ∧
      DirectCoverage w D p₄ p₅ u₀ u₁ ∧ ResidualMiss w t f u₀ u₁ ∧
      (∀ x y, val u₂ x y → BothExtensions w a L W i j c₀ c₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ y) ∧
      (ReachesOnSections w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    D₀ D₁ D₂ t u₀ u₁ u₂ S p₄ p₅ f D) ∧
      IncompatibleSections w a L W I z o X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ t f

theorem FixedDiagram.incidentSections (H : ZF V) (data : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ad : AD w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (left : local₀ → j ∉ a) (right' : local₁ → j ∉ a)
    (comp : PatternComparison w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      False False local₀ local₁ local₂ local₃)
    (gt : graph t (el X) (cls (el X) (meet R a))) (rt : ∀ x D, val t x D → rawClass X R a x D)
    (ls : MapList X R a θ F₀) (fi : val F₀ n f)
    (split : SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D) :
    IncidentSections w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p := by
  intro U₀ U₁ joint back
  have pat := comp.pattern
  obtain ⟨r,x,y,D₀,D₁,J,b,Z,rx,_,rd,rr,pr,pd,gb,pb,dx,tx,zx,pre,head,dj,sp,l',r',grid,cov,tail'⟩ :=
    data.incidentBackground H hw ha lad tw ad num bank chart mask pair' ka ki ij ia pat split.tests joint back
  have ends := data.freeMiddle H hw ha lad tw ka pat left right' dx tx zx pre head dj sp
  obtain ⟨D₂,mid,seed⟩ := comp.extend D₀ D₁ Z ends
  have ext' := mid.extensions H hw ha ia ki ij pat seed l' r' grid
  obtain ⟨f₀,g₀,g₁,h₀,h₁,u₀,u₁,u₂,m₀,m₁,m₂,ch,obs⟩ :=
    split.everySeed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ comp D₀ D₁ D₂ seed
  have cover := cov D₀ D₁ rd rr D₂ _ _ _ _ _ _ _ _ _ _ _ _ ch
  have miss := cover.transfer ⟨ch.left.chart,ch.right.chart⟩ split.independent
  have fin := obs.finiteFailure ch gt (ls.2 n f fi) cover
  have trees : AddressTrees w a L W := ⟨hw,ha,lad,data.spaced,data.words⟩
  have reach := fin.reachSections H hw ad trees num bank chart ka pat ch pair'.graphs
  exact ⟨r,b,D₀,D₁,Z,D₂,(typed pair'.splice.product.fst rx).1,gb,pr,pb,pd,rd,rr,tail',mid,seed,ext',
    f₀,g₀,g₁,h₀,h₁,u₀,u₁,u₂,m₀,m₁,m₂,ch,obs,cover,miss,
    fun _ _ xy => ext'.install H ha ia ki ij ch.mid xy,reach,
    reach.incompatible H data hw ha lad tw gt rt (ls.2 n f fi) split.tests split.independent⟩

end IU4102.Native
