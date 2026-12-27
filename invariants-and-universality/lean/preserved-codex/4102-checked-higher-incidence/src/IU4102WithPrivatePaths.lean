import IU4102PrivatePaths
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



/-- Private part extensions at k hold on the constructed backgrounds.
The two k+1 member extensions also persist under all changes at k. -/
def WithPrivatePaths (w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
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
      ∃ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ m₀ m₁ m₂,
      ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ ∧
      ThreeTestObstruction w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S p₄ p₅ m₀ m₁ m₂ f D priv₀ priv₁ ∧
      ∀ x y, val u₂ x y → BothExtensions w a L W i j c₀ c₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ y

theorem AllIncidences.privatePaths (H : ZF V) (hw : omega w) (ha : ord a)
    (ad : AD w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (all' : AllIncidences w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁) :
    WithPrivatePaths w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁ := by
  intro U₀ U₁ joint back
  obtain ⟨L',gl,get₀⟩ := pat.out₀.common.privateTests H hw ad num bank chart ka ki ia joint
  obtain ⟨R',gr,get₁⟩ := pat.out₁.common.privateTests H hw ad num bank chart ka ki ia joint
  obtain ⟨T',gt,get⟩ := intersectTests H hw gl gr
  have prod := pair'.splice.product
  obtain ⟨P',gp,passes⟩ := doubleTests H hw gt prod.openProjection prod.swap.openProjection
  obtain ⟨J',gj,read⟩ := intersectTests H hw joint gp
  obtain ⟨A,ga,run⟩ := partTests H hw ad num bank chart ka ki ia (Incident c₂)
    (both (siblingsF 3 4 5 6 7 2 0) (incidentF 8 0)) (push a (push L (push W (push k fun _ => c₂))))
    (by intros; simp only [andS,siblingsS,incidentS,push]) pat.parts.reserve.common
  obtain ⟨B',gb',reserve⟩ := intersectTests H hw back ga
  obtain ⟨r,b,Y₀,Y₁,Z,l,A',G',D₀,D₁,D₂,gr',gb,pr,pb,pd,rd,rr,⟨Y,by',post⟩,jl,left,right',
    mid,seed,ext',rest⟩ := all' J' B' gj gb'
  obtain ⟨pu,pt⟩ := (read r).mp pr
  obtain ⟨pv,pa⟩ := (reserve b).mp pb
  obtain ⟨x,rx,xd⟩ := (pair'.fst r Y₀).mp rd
  obtain ⟨y,ry⟩ := total prod.snd gr'
  obtain ⟨V',yy⟩ := total chart.fn (typed prod.snd ry).2
  have tail' := ((pair'.evaluate H hw num bank chart mask (ha.1 k ka) rx ry xd yy).2 Y₁ rr).2
  obtain ⟨px,py⟩ := passes r x y rx ry pt
  have trial := (run b Y by' pa).after H hw ha ka ki ia post
  exact ⟨r,b,Y₀,Y₁,Z,l,A',G',D₀,D₁,D₂,gr',gb,pu,pv,pd,rd,rr,⟨Y,by',post⟩,jl,left,right',mid,seed,ext',
    mid.reserveTrials H hw trial,fun h' => left.privateTrials H hw ha ia ki ij (get₀ x Y₀ xd ((get x).mp px).1 h'),
    fun h' => right'.privateTrials H hw ha ia ki ij
      ((get₁ y V' yy ((get y).mp py).2 h').after H hw ha ka ki ia tail'),rest⟩

end IU4102.Native
