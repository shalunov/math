import IU4102PhysicalCoverage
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


def RawAfter (a D T k : V) : Prop :=
  ∀ i, i ∈ a → i ∉ k → ∀ f, val D i f ↔ val T i f

theorem PhysicalChart.retain (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (xd : val p x D) (yt : val p y T) (ia : i ∈ a)
    (same : ∀ j m n u, CellPosition w I z o N j i m n → (val x j u ↔ val y j u)) :
    ∀ f, val D i f ↔ val T i f := by
  have rd := (chart.space D).mp (typed chart.fn xd).2
  have rt := (chart.space T).mp (typed chart.fn yt).2
  apply rawByCells H rd rt ia
  intro m v mw mv
  obtain ⟨b,mb⟩ := bank.slot ia mw
  have eq (n t : V) (nw : n ∈ w) : TrialDigit w I z o x b n t ↔ TrialDigit w I z o y b n t := by
    obtain ⟨j,pos⟩ := bank.position H hw num ia mw nw
    exact (pos.digit H hw num bank mb x t).trans ((same j m n t pos).trans
      (pos.digit H hw num bank mb y t).symm)
  have zero (n : V) (nw : n ∈ w) : ZeroTrial w I z o x b n ↔ ZeroTrial w I z o y b n :=
    ⟨fun ⟨t,h',z'⟩ => ⟨t,(eq n t nw).mp h',z'⟩,
      fun ⟨t,h',z'⟩ => ⟨t,(eq n t nw).mpr h',z'⟩⟩
  apply (chart.cell bank yt mb).mpr
  rcases (chart.cell bank xd mb).mp mv with ⟨zi,gv,test⟩|⟨si,test⟩|⟨li,gv,test⟩
  · refine .inl ⟨zi,gv,fun n t => (test n t).trans ?_⟩
    by_cases nw : n ∈ w
    · unfold TrialBit
      rw [zero n nw]
    exact iff_of_false (fun e' => nw e'.1) (fun e' => nw e'.1)
  · refine .inr (.inl ⟨si,fun n => (test n).trans ?_⟩)
    by_cases nw : n ∈ w
    · rw [zero n nw]
    exact iff_of_false (fun e' => nw e'.1) (fun e' => nw e'.1)
  · refine .inr (.inr ⟨li,gv,fun n t => (test n t).trans ?_⟩)
    by_cases nw : n ∈ w
    · rw [eq n t nw]
    exact iff_of_false (fun e' => nw e'.1) (fun e' => nw e'.1)

theorem PhysicalChart.splice (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (ka : sub k a) (xd : val p x D) (yt : val p y T) (lr : val p l r)
    (join : FixedHead w x S y l) : RawBelow D r k ∧ RawAfter a T r k := by
  constructor
  · intro i ik
    apply chart.retain H hw num bank xd lr (ka i ik)
    exact fun _ _ _ t pos => join.head _ t ((pos.head num bank mask).mpr ik)
  intro i ia ik
  apply chart.retain H hw num bank yt lr ia
  exact fun _ _ _ t pos => (join.tail (fun js => ik ((pos.head num bank mask).mp js)) t).symm

theorem sameSplice (H : ZF V)
    (step : FixedHead w x S y u) (out : FixedHead w u S t v) (ref' : FixedHead w x S t r) :
    v = r := by
  apply graphValUnique H out.1 ref'.1
  intro n b
  by_cases ns : n ∈ S
  · exact (out.head n b ns).symm.trans ((step.head n b ns).symm.trans (ref'.head n b ns))
  exact (out.tail ns b).trans (ref'.tail ns b).symm


end IU4102.Native
