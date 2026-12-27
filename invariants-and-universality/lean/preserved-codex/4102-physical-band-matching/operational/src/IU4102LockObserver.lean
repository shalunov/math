import IU4102LockEscape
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



set_option maxHeartbeats 1900000 in
theorem ObserverPassages.bottomBoundary (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ad : AD w)
    (testsS : RealTests w S) (character : ∀ x, maps x w w → (Passes w S x ↔ FreeColumns w I z o x))
    (obs : ObserverPassages w a L W X O R B E I z o N θ F₀ t T S p u v J) (zk : void k) (ki : succ k i) (ia : i ∈ a) :
    ∃ S' g p₄ p₅, (∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) ∧
      IndependentChart w X p u v S' g p₄ p₅ ∧
      ∀ n f b, val F₀ n f → val J n b → k ∈ b → ∃ D, SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D ∧
        ∀ priv₁ local₀ local₁ local₂ local₃ : Prop,
      ∃ j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃, succ i j ∧
        DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
          True priv₁ local₀ local₁ local₂ local₃ ∧
        ∃ T₀ D' M r l D₀ D₁ D₂ s, TraceTests w I z o i c₃ p₄ T₀ ∧ SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D' ∧
          (∀ x, Passes w D' x ↔ Passes w D x ∧ Passes w T₀ x) ∧
          maps r w w ∧ Passes w D' r ∧ SafeSection w u v M D' r ∧ TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧
          maps s w w ∧ Locks u v M r s ∧ val p₄ s D₀ ∧ val p₅ s D₁ ∧
          OperationalClash w a L W I z o N k u v M r p₄ p₅ D₀ D₁ T₀ D' s ∧ MeetsByIndex w a L W p₄ p₅ T₀ D₀ D₁ := by
  have ka := trees.height.1 i ia k (succMem ki)
  obtain ⟨S',g,p₄,p₅,mask,pair',supply⟩ := obs k ka
  refine ⟨S',g,p₄,p₅,mask,pair',?_⟩
  intro n f b nf nb kb
  obtain ⟨D,split,patterns⟩ := supply n f b nf nb kb
  refine ⟨D,split,?_⟩
  intro a₀ a₁ a₂ a₃ b₃
  obtain ⟨i',j,c₀,c₁,c₂,c₃,c₄,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃,e₀,e₁,e₂,e₃,ki',ij,comp,go,_⟩ :=
    patterns True a₀ a₁ a₂ a₃ b₃
  cases succEq H ki ki'
  refine ⟨j,c₀,c₁,c₂,c₃,c₄,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃,e₀,e₁,e₂,e₃,ij,comp.pattern,?_⟩
  obtain ⟨T₀,D',M,r,l,D₀,D₁,D₂,s,tests,split',join,gr,pass,safe,tri,tr,gs,lock,sd,st,clash⟩ :=
    (go ia).traceClash H trees num bank chart pair' ka ki ia zk ij ad mask testsS character comp.pattern.out₀ split
  exact ⟨T₀,D',M,r,l,D₀,D₁,D₂,s,tests,split',join,gr,pass,safe,tri,gs,lock,sd,st,
    clash.escape H trees num bank chart pair' ka ki ia mask zk tests comp.pattern.out₀.common tr⟩


end IU4102.Native
