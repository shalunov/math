import IU4102PassFits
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


def PassingSupply (w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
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
      Passage w a L W I z o N k i j l p₂ p₃ e₂ e₃ p₄ p₅ D₀ D₁ D t f ∧
      ∃ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ m₀ m₁ m₂,
      ThreeCharts w I z o a X k c₀ c₁ c₃ c₄ D₀ D₁ D₂ f₀ g₀ g₁ h₀ h₁ u₀ u₁ u₂ ∧
      ThreeTestObstruction w a L W X O R B E I z o k i j c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      D₀ D₁ D₂ θ F₀ t T u₀ u₁ u₂ S p₄ p₅ m₀ m₁ m₂ f D priv₀ priv₁ ∧
      ∀ x y, val u₂ x y → BothExtensions w a L W i j c₀ c₁ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ y

def ObserverPassages (w a L W X O R B E I z o N θ F₀ t T S p u v J : V) : Prop :=
  ∀ k, k ∈ a → ∃ S' g p₄ p₅,
    (∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) ∧
    IndependentChart w X p u v S' g p₄ p₅ ∧
    ∀ n f b, val F₀ n f → val J n b → k ∈ b → ∃ D,
      SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D ∧
      ∀ priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop,
      ∃ i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃, succ k i ∧ succ i j ∧
        PatternComparison w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
          priv₀ priv₁ local₀ local₁ local₂ local₃ ∧
        (i ∈ a → PassingSupply w a L W X O R B E I z o N θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p priv₀ priv₁) ∧
        (i ∈ a → ¬ priv₀ → ¬ priv₁ → (local₀ → j ∉ a) → (local₁ → j ∉ a) →
          IncidentSections w a L W X O R B E I z o θ F₀ t T S k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ f D p)

theorem ObserverWindows.passing (H : ZF V) (trees : AddressTrees w a L W) (ad : AD w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (obs : ObserverWindows w a L W X O R B E I z o N θ F₀ t T S p u v J) :
    ObserverPassages w a L W X O R B E I z o N θ F₀ t T S p u v J := by
  intro k ka
  obtain ⟨S',g,p₄,p₅,mask,pair',get⟩ := obs _ ka
  refine ⟨S',g,p₄,p₅,mask,pair',?_⟩
  intro n f b nf nb kb
  obtain ⟨D,split,tests⟩ := get n f b nf nb kb
  refine ⟨D,split,?_⟩
  intro priv₀ priv₁ local₀ local₁ local₂ local₃
  obtain ⟨i,j,c₀,c₁,c₂,c₃,c₄,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃,e₀,e₁,e₂,e₃,ki,ij,comp,with',sections⟩ :=
    tests priv₀ priv₁ local₀ local₁ local₂ local₃
  refine ⟨i,j,c₀,c₁,c₂,c₃,c₄,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃,e₀,e₁,e₂,e₃,ki,ij,comp,
    ?_,sections⟩
  intro ia U₀ U₁ joint back
  obtain ⟨r,b',Y₀,Y₁,Z,l,A',G',D₀,D₁,D₂,gr',gb,pr,pb,pd,rd,rr,post,jl,left,right',
    mid,seed,ext',rest,privA,privB,tri,obstruction⟩ := with' ia U₀ U₁ joint back
  exact ⟨r,b',Y₀,Y₁,Z,l,A',G',D₀,D₁,D₂,gr',gb,pr,pb,pd,rd,rr,post,jl,left,right',
    mid,seed,ext',rest,privA,privB,tri,tri.outer.passage H trees.nats ad num bank chart pair'
      ka ia ki ij jl split.tests split.independent,obstruction⟩



end IU4102.Native
