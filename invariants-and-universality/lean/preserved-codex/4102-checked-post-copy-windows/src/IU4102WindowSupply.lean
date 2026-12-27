import IU4102TripleWindows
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



/-- The passing test on r is explicitly on the original precopy pair.
TripleWindows acts on the actual modified outputs. -/
def WindowSupply (w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
    p₄ p₅ f D p : V) (priv₀ priv₁ : Prop) : Prop :=
  ∀ U₀ U₁, RealTests w U₀ → RealTests w U₁ →
    ∃ r b Y₀ Y₁ Z l A G D₀ D₁ D₂, maps r w w ∧ maps b w w ∧ Passes w U₀ r ∧ Passes w U₁ b ∧
      Passes w D r ∧ val p₄ r Y₀ ∧ val p₅ r Y₁ ∧ (∃ Y, val p b Y ∧ RawAfter a Y Z k) ∧
      succ j l ∧ PreparedSide w a L W k i j l c₃ p₂ q₂ e₂ Y₀ A D₀ ∧
      PreparedSide w a L W k i j l c₄ p₃ q₃ e₃ Y₁ G D₁ ∧
      MiddleRealization w a k c₂ D₀ D₁ Z i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂ ∧
      TripleSeed X B E k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ D₀ D₁ D₂ ∧
      BothExtensions w a L W i j c₀ c₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D₂ ∧
      PartTrials w a L W k i D₂ (Incident c₂) ∧
      (priv₀ → PartTrials w a L W k i D₀ (fun m => ¬ Incident c₃ m)) ∧
      (priv₁ → PartTrials w a L W k i D₁ (fun m => ¬ Incident c₄ m)) ∧
      TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧
      ∃ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ m₀ m₁ m₂,
      ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ ∧
      ThreeTestObstruction w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S p₄ p₅ m₀ m₁ m₂ f D priv₀ priv₁ ∧
      ∀ x y, val u₂ x y → BothExtensions w a L W i j c₀ c₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ y

theorem WithPrivatePaths.windows (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (ad : AD w)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ priv₀ priv₁ local₀ local₁ local₂ local₃)
    (with' : WithPrivatePaths w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁) : WindowSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁ := by
  intro U₀ U₁ joint back
  have hw := trees.nats
  obtain ⟨L',gl,get₀⟩ := pat.out₀.postCopyTests H ad trees num bank chart ka ki ij ia
  obtain ⟨R',gr,get₁⟩ := pat.out₁.postCopyTests H ad trees num bank chart ka ki ij ia
  obtain ⟨T',gt,get⟩ := intersectTests H hw gl gr
  have prod := pair'.splice.product
  obtain ⟨P',gp,passes⟩ := doubleTests H hw gt prod.openProjection prod.swap.openProjection
  obtain ⟨J',gj,read⟩ := intersectTests H hw joint gp
  obtain ⟨r,b,Y₀,Y₁,Z,l,A',G',D₀,D₁,D₂,gr',gb,pr,pb,pd,rd,rr,post,jl,left,right',
    mid,seed,ext',rest,privA,privB,obstruction⟩ := with' J' U₁ gj back
  obtain ⟨pu,pt⟩ := (read r).mp pr
  obtain ⟨x,rx,xd⟩ := (pair'.fst r Y₀).mp rd
  obtain ⟨y,ry⟩ := total prod.snd gr'
  obtain ⟨V',yy⟩ := total chart.fn (typed prod.snd ry).2
  have tail' := ((pair'.evaluate H hw num bank chart mask (trees.height.1 k ka) rx ry xd yy).2 Y₁ rr).2
  obtain ⟨px,py⟩ := passes r x y rx ry pt
  have tests₀ := get₀ x Y₀ Y₀ A' D₀ l xd ((get x).mp px).1 (fun _ _ _ _ => Iff.rfl) left privA
  have tests₁ := get₁ y V' Y₁ G' D₁ l yy ((get y).mp py).2 tail' right' privB
  exact ⟨r,b,Y₀,Y₁,Z,l,A',G',D₀,D₁,D₂,gr',gb,pu,pb,pd,rd,rr,post,jl,left,right',mid,seed,ext',
    rest,privA,privB,tripleWindows H trees num bank chart mask pair' ka ki ij jl ia pat seed ext' tests₀ tests₁,
    obstruction⟩

end IU4102.Native
