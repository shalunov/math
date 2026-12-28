import IU4102LockTransport
import IU4102NativeStartLocked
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



/-- Relative code motion uses the original same-prefix charts and the
same underlying index action on common rows. The raw right stream
itself need not agree below the split. -/
theorem IndependentChart.moveProjectedPair (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ n, n ∈ S' ↔ n ∈ w ∧ HeadMask w I z o N k n)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a)
    (left : TreeAction w a L W U₀) (right' : TreeAction w a L W U₁)
    (below' : BankBelow U₀ U₁ k)
    (rx : val u r x) (ry : val v r y) (sx : val u s x₀) (sy : val v s y₀)
    (mx : CodeMotion w I z o N L W U₀ x x₀)
    (my' : CodeMotion w I z o N L W U₁ y y₀)
    (r₀ : val p₄ r D₀) (r₁ : val p₅ r D₁) (s₀ : val p₄ s Y₀) (s₁ : val p₅ s Y₁) :
    DiagramMove w a L W U₀ D₀ Y₀ ∧ DiagramMove w a L W U₁ D₁ Y₁ := by
  let prod := pair'.splice.product
  obtain ⟨l,rl,lD⟩ := (pair'.fst _ _).mp r₀
  obtain ⟨t,st,tY⟩ := (pair'.fst _ _).mp s₀
  cases unique prod.fst rx rl
  cases unique prod.fst sx st
  have first := mx.diagram H num bank trees left chart lD tY
  obtain ⟨E,ye⟩ := total chart.fn (typed prod.snd ry).2
  obtain ⟨F',yF⟩ := total chart.fn (typed prod.snd sy).2
  have second := my'.diagram H num bank trees right' chart ye yF
  obtain ⟨rhead,rtail⟩ := pair'.actualRightSuffix H trees.nats num bank chart mask
    (trees.height.1 _ ka) rx ry lD ye r₁
  obtain ⟨shead,stail⟩ := pair'.actualRightSuffix H trees.nats num bank chart mask
    (trees.height.1 _ ka) sx sy tY yF s₁
  have rd := (chart.space _).mp (typed pair'.graphs.2 r₁).2
  have rt := (chart.space _).mp (typed pair'.graphs.2 s₁).2
  obtain ⟨Z,zr,get⟩ := right'.diagram H trees rd
  have now : DiagramMove w a L W U₁ D₁ Z := ⟨right',rd,zr,(get Z).mpr rfl⟩
  have next := first.below H trees now ka below' rhead
  have eq : Z = Y₁ := by
    apply graphValUnique H zr.family rt.family
    intro j f
    by_cases jk : j ∈ k
    · exact (next j jk f).symm.trans (shead j jk f)
    by_cases ja : j ∈ a
    · exact (now.acts.2 j f).trans ((second.rankTransfer (rtail j ja jk) (stail j ja jk) f).symm)
    exact iff_of_false (fun jf => ja (typed zr.family jf).1) (fun jf => ja (typed rt.family jf).1)
  exact ⟨first,eq ▸ now⟩

#print axioms IndependentChart.moveProjectedPair
end IU4102.Native
