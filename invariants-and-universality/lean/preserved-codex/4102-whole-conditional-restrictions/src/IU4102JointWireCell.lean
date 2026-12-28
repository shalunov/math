import IU4102JointWireBounds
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

def LabelRead (w I z o k h D y : V) : Prop :=
  ∀ m b x, val h m b → rel D k m x → TrialCell w I z o y k b x

def labelReadF (w I z o k h D y : Nat) : F :=
  .all (.all (.all (.imp (valF (h+3) 2 1) (.imp (relF (D+3) (k+3) 2 0)
    (trialCellF (w+3) (I+3) (z+3) (o+3) (y+3) (k+3) 1 0)))))

theorem labelReadS (ρ : Nat → V) (w I z o k h D y : Nat) :
    sat (labelReadF w I z o k h D y) ρ ↔
    LabelRead (ρ w) (ρ I) (ρ z) (ρ o) (ρ k) (ρ h) (ρ D) (ρ y) := by
  simp only [labelReadF,LabelRead,sat,valS,relS,trialCellS,push]

theorem FirstNumber.aligned (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (key : FirstNumber w I z o b n l) (bw : b ∈ w) (nw : n ∈ w)
    (cell : TrialCell w I z o y k b x) :
    (ColumnZero k x n ↔ VacantDigit y l) ∧ (lim k → ∀ v, val x n v ↔ val y l v) := by
  obtain ⟨j,_,read⟩ := firstNumber H hw num bw nw
  have eq : ∀ v, TrialDigit w I z o y b n v ↔ val y l v := by
    intro v
    constructor
    · rintro ⟨r,br,rv⟩
      cases ((read r).mp br).trans ((read l).mp key).symm
      exact rv
    exact fun lv => ⟨l,key,lv⟩
  exact ⟨(cell.zero nw).trans (by simp only [ZeroTrial,VacantDigit,eq]),
    fun lk v => ((cell.atLimit lk).2 _ v).trans ((and_iff_right nw).trans (eq v))⟩

theorem RawAddressData.sameBaseColumn (H : ZF V) (zk : void k)
    (raw : RawAddressData w a D) (raw' : RawAddressData w a Y)
    (mx : rel D k m x) (my' : rel Y k m y)
    (eq : ∀ n, n ∈ w → (ColumnZero k x n ↔ ColumnZero k y n)) : x = y := by
  obtain ⟨f,kf,fx⟩ := mx
  obtain ⟨g,kg,gy⟩ := my'
  have gx := (typed (raw.base _ _ kf zk) fx).2
  have gy' := (typed (raw'.base _ _ kg zk) gy).2
  have zero {t n u : V} (gt : graph t (el w) Bits) (nu : val t n u) :
      ColumnZero k t n ↔ void u := by
    constructor
    · rintro (⟨_,v,nv,zv⟩|⟨⟨j,jk⟩,_⟩)
      · cases unique gt nu nv
        exact zv
      exact (zk _ (succMem jk)).elim
    exact fun zu => .inl ⟨.inl zk,u,nu,zu⟩
  apply graphValUnique H gx gy'
  intro n u
  by_cases nw : n ∈ w
  · obtain ⟨v,nv⟩ := total gx nw
    obtain ⟨t,nt⟩ := total gy' nw
    have e' := (zero gx nv).symm.trans ((eq _ nw).trans (zero gy' nt))
    have same : v = t := by
      by_cases zv : void v
      · exact emptyEq H zv (e'.mp zv)
      obtain ⟨r,zr,rv⟩ := (typed gx nv).2.resolve_left zv
      obtain ⟨s,zs,st⟩ := (typed gy' nt).2.resolve_left (fun h => zv (e'.mpr h))
      cases emptyEq H zr zs
      exact ext H fun q => (rv q).trans (st q).symm
    subst t
    exact ⟨fun nu => (unique gx nv nu) ▸ nt,fun nu => (unique gy' nt nu) ▸ nv⟩
  exact iff_of_false (fun h => nw (typed gx h).1) (fun h => nw (typed gy' h).1)

end IU4102.Native
