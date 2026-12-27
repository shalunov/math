import IU4102LockRequest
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



theorem CodeMotion.cite (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ki : succ k i) (ia : i ∈ a) (zk : void k) (per : TreeAction w a L W U)
    (gx : maps x w w) (motion : CodeMotion w I z o N L W U x y)
    (head' : ∀ j, j ∈ M ↔ j ∈ w ∧ HeadMask w I z o N i j)
    (same : SameWord y t M) (d : V) : SlotDigits w I z o N k U x t d := by
  obtain ⟨g,lift'⟩ := liftGraph H num bank per trees
  have xy := (lift'.read _ _).mpr ⟨gx,motion⟩
  intro j l n m c v _ pos ml atC
  obtain ⟨b,bw,lb⟩ := trees.nats.1.2 _ (per.types ml).2.2
  obtain ⟨h,fit,send⟩ := per.stripHistory H trees (per.types ml).1 bw
  obtain ⟨m',lm⟩ := total fit.1 (succMem lb)
  cases per.distinct ml (send l m' lm)
  exact (same j v ((pos.head num bank head').mpr (succMem ki))).symm.trans
    (lift'.stripRead H trees num bank ki ia zk per send xy lm pos atC v)

def PhysicalStart (w a L W I z o N k u v p₄ p₅ D₀ D₁ r : V) : Prop :=
  ∀ U₀ U₁ Y₀ Y₁, DiagramMove w a L W U₀ D₀ Y₀ → DiagramMove w a L W U₁ D₁ Y₁ →
    ∃ s, maps s w w ∧ ∀ d, d ∈ w → CitesBottom w I z o N k u v r s U₀ U₁ d ∧
      ∀ J₀ J₁, MarkBank w a L W J₀ → MarkBank w a L W J₁ →
      ∃ S₀ S₁, MarkBank w a L W S₀ ∧ MarkBank w a L W S₁ ∧
        IncludesMarks J₀ S₀ ∧ IncludesMarks J₁ S₁ ∧ PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ s d

theorem IndependentChart.physicalStart (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ki : succ k i) (ia : i ∈ a) (zk : void k)
    (r₀ : val p₄ r A) (r₁ : val p₅ r G)
    (left : RawBelow A D₀ i) (right' : RawBelow G D₁ i) : PhysicalStart w a L W I z o N k u v p₄ p₅ D₀ D₁ r := by
  intro U₀ U₁ Y₀ Y₁ mv₀ mv₁
  have prod := pair'.splice.product
  obtain ⟨M,head'⟩ := headMask H w I z o N i
  obtain ⟨x,rx,xA⟩ := (pair'.fst _ _).mp r₀
  obtain ⟨y,ry⟩ := total prod.snd (typed prod.fst rx).1
  have yg := (pair'.emptySplice H mask zk rx ry _).mp r₁
  obtain ⟨g₀,l₀⟩ := liftGraph H num bank mv₀.per trees
  obtain ⟨g₁,l₁⟩ := liftGraph H num bank mv₁.per trees
  obtain ⟨x₀,xx⟩ := total l₀.fn (typed prod.fst rx).2
  obtain ⟨x₁,yy⟩ := total l₁.fn (typed prod.snd ry).2
  have mx := ((l₀.read _ _).mp xx).2
  have my' := ((l₁.read _ _).mp yy).2
  obtain ⟨q,q₀,q₁⟩ := prod.pair x₀ x₁ mx.1 my'.1
  obtain ⟨Z₀,xz⟩ := total chart.fn mx.1
  obtain ⟨Z₁,yz⟩ := total chart.fn my'.1
  obtain ⟨s,gs,locks,sy,st⟩ := pair'.startLocked H trees num bank chart mask head' zk ia
    ((pair'.fst _ _).mpr ⟨_,q₀,xz⟩) ((pair'.emptySplice H mask zk q₀ q₁ _).mpr yz)
    ((chart.space _).mpr mv₀.target) ((chart.space _).mpr mv₁.target)
    (chart.moveBelow H trees num bank ia mv₀ left xA xz mx)
    (chart.moveBelow H trees num bank ia mv₁ right' yg yz my')
  refine ⟨s,gs,?_⟩
  intro d dw
  constructor
  · intro x' y' l m rx' ry' sl sm
    cases unique prod.fst rx rx'
    cases unique prod.snd ry ry'
    obtain ⟨xl,ym⟩ := locks _ _ _ _ q₀ q₁ sl sm
    exact ⟨mx.cite H trees num bank ki ia zk mv₀.per (typed prod.fst rx).2 head' xl d,
      my'.cite H trees num bank ki ia zk mv₁.per (typed prod.snd ry).2 head' ym d⟩
  intro J₀ J₁ m₀ m₁
  obtain ⟨S₀,b₀,inc₀,win₀⟩ := m₀.recordWindow H trees num bank mv₀ dw
  obtain ⟨S₁,b₁,inc₁,win₁⟩ := m₁.recordWindow H trees num bank mv₁ dw
  exact ⟨S₀,S₁,b₀,b₁,inc₀,inc₁,sy,st,mv₀,mv₁,fun j jk => (zk j jk).elim,
    b₀.1,b₁.1,dw,win₀,win₁⟩


end IU4102.Native
