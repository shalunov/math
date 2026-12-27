import IU4102LockMarked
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



def FiniteSelection (w a L W I z o N e k u v p₄ p₅ D t f D₀ D₁ r : V) : Prop :=
  PhysicalStart w a L W I z o N k u v p₄ p₅ D₀ D₁ r ∧
  ∀ S₀ S₁ U₀ U₁ Y₀ Y₁ s d, PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ s d → MarkBank w a L W S₀ → MarkBank w a L W S₁ → CitesBottom w I z o N k u v r s U₀ U₁ d →
    ∀ j₀ j₁ x₀ x₁ y₀ y₁, j₀ ∈ a → j₁ ∈ a → x₀ ∈ w → x₁ ∈ w → y₀ ∈ w → y₁ ∈ w →
    ∃ G₀ G₁, MarkBank w a L W G₀ ∧ MarkBank w a L W G₁ ∧
      IncludesMarks S₀ G₀ ∧ IncludesMarks S₁ G₁ ∧ BothWays G₀ U₀ j₀ x₀ y₀ ∧ BothWays G₁ U₁ j₁ x₁ y₁ ∧
      ∀ U₂ U₃, Revision w a L W k G₀ U₀ U₂ → Revision w a L W k G₁ U₁ U₃ →
        MarkedRefinement w a L W I z o N e k p₄ p₅ D t f D₀ D₁ G₀ G₁ U₂ U₃ s d

theorem Candidates.select (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a) (zk : void k) (choices : Candidates w a L W I z o N k u v p₄ p₅ D t f D₀ D₁ r) (start : PhysicalStart w a L W I z o N k u v p₄ p₅ D₀ D₁ r) :
    FiniteSelection w a L W I z o N e k u v p₄ p₅ D t f D₀ D₁ r := by
  refine ⟨start,?_⟩
  intro S₀ S₁ U₀ U₁ Y₀ Y₁ s d win m₀ m₁ cites
  intro j₀ j₁ x₀ x₁ y₀ y₁ ja jb xw xv yw yv
  obtain ⟨G₀,g₀,inc₀,track₀⟩ := m₀.track H trees win.move₀.per ja xw yw
  obtain ⟨G₁,g₁,inc₁,track₁⟩ := m₁.track H trees win.move₁.per jb xv yv
  exact ⟨G₀,G₁,g₀,g₁,inc₀,inc₁,track₀,track₁,fun _ _ =>
    choices.marked H trees num bank chart mask pair' ka zk start win cites g₀ g₁ inc₀ inc₁⟩

def BottomSelections (w a L W X O R B E I z o N e θ F₀ t T S p u v J : V) : Prop :=
  ∀ k i, void k → succ k i → i ∈ a →
    ∃ S' g p₄ p₅, (∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j) ∧
      IndependentChart w X p u v S' g p₄ p₅ ∧
      ∀ n f b, val F₀ n f → val J n b → k ∈ b → ∃ D, SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D ∧
        ∀ priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop,
        ∃ j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃,
        succ i j ∧ DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
          priv₀ priv₁ local₀ local₁ local₂ local₃ ∧

        (∃ r l D₀ D₁ D₂, maps r w w ∧ Passes w D r ∧ TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧ FiniteSelection w a L W I z o N e k u v p₄ p₅ D t f D₀ D₁ r) ∧
        ∀ T₀, RealTests w T₀ → ∃ D', SplitTests w a L W X O R B E I z o θ F₀ t T S k p₄ p₅ f D' ∧
          (∀ x, Passes w D' x ↔ Passes w D x ∧ Passes w T₀ x) ∧
          ∃ r l D₀ D₁ D₂, maps r w w ∧ Passes w D' r ∧ TripleWindows w a L W X B E I z o N k i j l c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ p₄ p₅ D₀ D₁ D₂ ∧
            FiniteSelection w a L W I z o N e k u v p₄ p₅ D' t f D₀ D₁ r

set_option maxHeartbeats 1500000 in
theorem ObserverPassages.selections (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ad : AD w)
    (obs : ObserverPassages w a L W X O R B E I z o N θ F₀ t T S p u v J) :
    BottomSelections w a L W X O R B E I z o N e θ F₀ t T S p u v J := by
  intro k i zk ki ia
  have ka := trees.height.1 _ ia _ (succMem ki)
  obtain ⟨S',g,p₄,p₅,mask,pair',go⟩ := obs.allBottomPatterns H trees num bank chart ad k i zk ki ia
  refine ⟨S',g,p₄,p₅,mask,pair',?_⟩
  intro n f b nf nb kb
  obtain ⟨D,split,patterns⟩ := go n f b nf nb kb
  refine ⟨D,split,?_⟩
  intro a₀ a₁ a₂ a₃ b₂ b₃
  obtain ⟨j,c₀,c₁,c₂,c₃,c₄,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃,e₀,e₁,e₂,e₃,ij,pat,
    ⟨r,l,D₀,D₁,D₂,gr,pd,tri,_,_,start,choices,_⟩,more⟩ := patterns a₀ a₁ a₂ a₃ b₂ b₃
  refine ⟨j,c₀,c₁,c₂,c₃,c₄,p₀,p₁,p₂,p₃,q₀,q₁,q₂,q₃,e₀,e₁,e₂,e₃,ij,pat,
    ⟨r,l,D₀,D₁,D₂,gr,pd,tri,choices.select H trees num bank chart mask pair' ka zk start⟩,?_⟩
  intro T₀ tests
  obtain ⟨D',split',join,r',l',Z₀,Z₁,Z₂,gr',pd',tri',_,_,start',choices',_⟩ := more T₀ tests
  exact ⟨D',split',join,r',l',Z₀,Z₁,Z₂,gr',pd',tri',
    choices'.select H trees num bank chart mask pair' ka zk start'⟩


end IU4102.Native
