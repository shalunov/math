import IU4102LockService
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



def SlotDigits (w I z o N k U x y d : V) : Prop :=
  ∀ j l n m c v, j ∈ d → CellPosition w I z o N j k l n → rel U k m l →
    CellPosition w I z o N c k m n → (val y j v ↔ val x c v)

def CitesBottom (w I z o N k u v r s U₀ U₁ d : V) : Prop :=
  ∀ x y l m, val u r x → val v r y → val u s l → val v s m →
    SlotDigits w I z o N k U₀ x l d ∧ SlotDigits w I z o N k U₁ y m d

theorem SlotDigits.preserve (cites : SlotDigits w I z o N k U x y d)
    (win : RecordedWindow w L W I z o N S U D d)
    (rev : Revision w a L W k S U U') : SlotDigits w I z o N k U' x y d := by
  intro j l n m c v jd pos ml atC
  obtain ⟨m',sm,m'l,_⟩ := win _ _ _ _ jd pos
  cases rev.per.distinct (rev.keep _ _ _ sm m'l) ml
  exact cites j l n _ c v jd pos m'l atC

theorem CitesBottom.preserve (cites : CitesBottom w I z o N k u v r s U₀ U₁ d)
    (win₀ : RecordedWindow w L W I z o N S₀ U₀ D₀ d)
    (win₁ : RecordedWindow w L W I z o N S₁ U₁ D₁ d)
    (left : Revision w a L W k S₀ U₀ U₂) (right' : Revision w a L W k S₁ U₁ U₃) :
    CitesBottom w I z o N k u v r s U₂ U₃ d := by
  intro x y l m rx ry sl sm
  obtain ⟨a',b'⟩ := cites _ _ _ _ rx ry sl sm
  exact ⟨a'.preserve win₀ left,b'.preserve win₁ right'⟩

theorem SlotDigits.fill (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ki : succ k i) (ia : i ∈ a) (zk : void k) (mask : ∀ j, j ∈ M ↔ BottomStrip w I z o N k b j) (per : TreeAction w a L W U)
    (gx : maps x w w) (gy : maps y w w) (motion : CodeMotion w I z o N L W U x t)
    (cites : SlotDigits w I z o N k U x y d) :
    ∃ l, maps l w w ∧ SameWord y l d ∧ SameWord t l M := by
  obtain ⟨l,gl,get⟩ := fixedHead H motion.1 M gy
  have mix := (get _).mpr rfl
  obtain ⟨g,lift'⟩ := liftGraph H num bank per trees
  have xt := (lift'.read x t).mpr ⟨gx,motion⟩
  refine ⟨l,gl,?_,mix.head⟩
  intro j v jd
  by_cases jm : j ∈ M
  · obtain ⟨l',n,_,pos⟩ := (mask _).mp jm
    obtain ⟨b',bw,lb⟩ := trees.nats.1.2 _ (pos.extent bank).2.2.1
    obtain ⟨h,fit,send⟩ := per.stripHistory H trees (pos.extent bank).2.1 bw
    obtain ⟨m,lm⟩ := total fit.1 (succMem lb)
    obtain ⟨c,atC⟩ := bank.position H trees.nats num (pos.extent bank).2.1 (typed fit.1 lm).2 pos.1
    exact (cites _ _ _ _ _ v jd pos (send _ _ lm) atC).trans
      ((lift'.stripRead H trees num bank ki ia zk per send xt lm pos atC v).symm.trans (mix.head j v jm))
  exact (mix.tail jm v).symm

theorem CitesBottom.align (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ki : succ k i) (ia : i ∈ a) (zk : void k) (prod : StreamProduct w u v) (mask : ∀ j, j ∈ M ↔ BottomStrip w I z o N k b j) (cites : CitesBottom w I z o N k u v r s U₀ U₁ d)
    (per₀ : TreeAction w a L W U₀) (per₁ : TreeAction w a L W U₁)
    (rx : val u r x) (ry : val v r y)
    (mx : CodeMotion w I z o N L W U₀ x x₀) (my' : CodeMotion w I z o N L W U₁ y x₁)
    (q₀ : val u q x₀) (q₁ : val v q x₁) (gs : maps s w w) (dw : d ∈ w) :
    ∃ s', maps s' w w ∧ SameWord s s' d ∧ Locks u v M q s' := by
  obtain ⟨l,sl⟩ := total prod.fst gs
  obtain ⟨m,sm⟩ := total prod.snd gs
  obtain ⟨left,right'⟩ := cites _ _ _ _ rx ry sl sm
  obtain ⟨l',gl,ll,xl⟩ := left.fill H trees num bank ki ia zk mask per₀ (typed prod.fst rx).2 (typed prod.fst sl).2 mx
  obtain ⟨m',gm,mm,ym⟩ := right'.fill H trees num bank ki ia zk mask per₁ (typed prod.snd ry).2 (typed prod.snd sm).2 my'
  obtain ⟨s',sl',sm'⟩ := prod.pair _ _ gl gm
  refine ⟨s',(typed prod.fst sl').1,(prod.prefixEq _ _ _ _ _ _ _ sl sm sl' sm' dw).mpr ⟨ll,mm⟩,?_⟩
  intro x' y' l₀ l₁ qx qy s₀ s₁
  cases unique prod.fst q₀ qx
  cases unique prod.snd q₁ qy
  cases unique prod.fst sl' s₀
  cases unique prod.snd sm' s₁
  exact ⟨xl,ym⟩


end IU4102.Native
