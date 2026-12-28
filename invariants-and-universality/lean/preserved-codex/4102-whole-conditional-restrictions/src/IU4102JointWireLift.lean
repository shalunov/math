import IU4102JointWireRead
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

variable {P' : V}

theorem LabelRead.sameCell {x' : V} (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (gh : maps h w w) (gy : maps y w w)
    (one : LabelRead w I z o k h D y) (two : LabelRead w I z o k h T y)
    (mw : m ∈ w) (mx : rel D k m x) (mz : rel T k m x') : x = x' := by
  obtain ⟨b,mb⟩ := total gh mw
  obtain ⟨_,_,test⟩ := trialCell H hw num gy k (typed gh mb).2
  exact ((test _).mp (one _ _ _ mb mx)).trans ((test _).mp (two _ _ _ mb mz)).symm

theorem LabelRead.near (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ka : k ∈ a) (zk : void k)
    (ch : SplitChart w I z o a D k h X u)
    (old : LabelRead w I z o k h D x) (new' : val u y T)
    (bound : ∀ r s, LabelWire w I z o N k h r s → r ∈ d → s ∈ l)
    (eq : SameWord x y l) : Near w I z o N d D T := by
  intro r i m n t v rd pos mt mv
  by_cases ik : i = k
  · subst i
    obtain ⟨_,_,mw,nw⟩ := pos.extent bank
    obtain ⟨b,mb⟩ := total ch.slots mw
    obtain ⟨s,_,read⟩ := firstNumber H hw num (typed ch.slots mb).2 nw
    have key := (read s).mpr rfl
    have sl := bound r s ⟨m,n,b,pos,mb,key⟩ rd
    have same : VacantDigit x s ↔ VacantDigit y s := by
      simp only [VacantDigit,eq s _ sl]
    exact ⟨(old.seen H hw num ch.slots _ _ _ _ _ mb mt nw key).trans
      (same.trans ((ch.produces ka new').seen H hw num ch.slots _ _ _ _ _ mb mv nw key).symm),
      fun lk => (lk.1 zk).elim⟩
  obtain ⟨g,ig,gv⟩ := mv
  cases ch.base.cellUnique mt ⟨g,(ch.away new' ik g).mpr ig,gv⟩
  exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩

theorem SeenBase.mix (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ka : k ∈ a) (gh : maps h w w) (rd : RawAddressData w a D)
    (old : SeenBase w I z o k h D x) (new' : SeenBase w I z o k h Y y)
    (bound : ∀ r s, LabelWire w I z o N k h r s → s ∈ d → r ∈ l)
    (near : Near w I z o N l D Y) (fix : FixedHead w x d y t) :
    SeenBase w I z o k h Y t := by
  intro m b n v s mb mv nw key
  by_cases sd : s ∈ d
  · have mw := (typed gh mb).1
    obtain ⟨r,pos⟩ := bank.position H hw num ka mw nw
    obtain ⟨u,mu⟩ := rd.cellAt ka mw
    have rl := bound r s ⟨m,n,b,pos,mb,key⟩ sd
    have same : VacantDigit x s ↔ VacantDigit t s := by simp only [VacantDigit,fix.head s _ sd]
    exact (near _ _ _ _ _ _ rl pos mu mv).1.symm.trans
      ((old _ _ _ _ _ mb mu nw key).trans same)
  have same : VacantDigit t s ↔ VacantDigit y s := by simp only [VacantDigit,fix.tail sd]
  exact (new' _ _ _ _ _ mb mv nw key).trans same.symm

end IU4102.Native
