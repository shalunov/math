import IU4102NativeRelativeSplice
import IU4102LockFixedInput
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

/-- Lock the original two raw words through i while obtaining the
requested two projected diagrams. The right raw word below k may
differ from its projected prefix, and is never silently identified
with it. -/
theorem IndependentChart.startLockedAtSplit (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (head' : ∀ n, n ∈ M ↔ n ∈ w ∧ HeadMask w I z o N i n)
    (ki : sub k i) (ia : i ∈ a) (ry : val p₄ r Y₀) (rt : val p₅ r Y₁)
    (dx : D₀ ∈ X) (ex : D₁ ∈ X) (left : RawBelow Y₀ D₀ i) (right' : RawBelow Y₁ D₁ i) :
    ∃ s, maps s w w ∧ Locks u v M r s ∧ val p₄ s D₀ ∧ val p₅ s D₁ := by
  let prod := pair'.splice.product
  have ka := fun j jk => trees.height.1 _ ia _ (ki j jk)
  obtain ⟨x,rx,xy⟩ := (pair'.fst _ _).mp ry
  obtain ⟨y,ry'⟩ := total prod.snd (typed prod.fst rx).1
  obtain ⟨rawY,yr⟩ := total chart.fn (typed prod.snd ry').2
  have orig := pair'.actualRightSuffix H trees.nats num bank chart mask ka rx ry' xy yr rt
  obtain ⟨l,ld,xl⟩ := chart.replaceHead H trees num bank head' ia xy dx left
  obtain ⟨y₁,yd⟩ := chart.onto H trees.nats num bank _ ex
  obtain ⟨m,gm,get⟩ := fixedHead H (typed chart.fn yr).1 M (typed chart.fn yd).1
  have ym := (get m).mpr rfl
  obtain ⟨rawM,mm⟩ := total chart.fn gm
  have inner := chart.splice H trees.nats num bank head' (trees.height.1 _ ia) yr yd mm ym
  obtain ⟨s,sl,sm⟩ := prod.pair l m (typed chart.fn ld).1 gm
  obtain ⟨q,sq⟩ := total pair'.splice.openMap.fn (typed prod.fst sl).1
  obtain ⟨F',qf⟩ := total chart.fn (typed pair'.splice.openMap.fn sq).2
  have sf := (pair'.snd _ _).mpr ⟨q,sq,qf⟩
  have new' := pair'.actualRightSuffix H trees.nats num bank chart mask ka sl sm ld mm sf
  have eq : F' = D₁ := by
    apply graphValUnique H ((chart.space _).mp (typed chart.fn qf).2).family ((chart.space _).mp ex).family
    intro j f
    by_cases jk : j ∈ k
    · exact (new'.1 j jk f).symm.trans ((left _ (ki _ jk) _).symm.trans
        ((orig.1 j jk f).trans (right' _ (ki _ jk) _)))
    by_cases ja : j ∈ a
    · refine (new'.2 j ja jk f).symm.trans ?_
      by_cases ji : j ∈ i
      · exact (inner.1 j ji f).symm.trans ((orig.2 j ja jk f).trans (right' j ji f))
      exact (inner.2 j ja ji f).symm
    exact iff_of_false (fun fv => ja (typed ((chart.space _).mp (typed chart.fn qf).2).family fv).1)
      (fun fv => ja (typed ((chart.space _).mp ex).family fv).1)
  refine ⟨s,(typed prod.fst sl).1,?_,(pair'.fst _ _).mpr ⟨l,sl,ld⟩,eq ▸ sf⟩
  intro x' y' l' m' rx' ry'' sl' sm'
  cases unique prod.fst rx rx'
  cases unique prod.snd ry' ry''
  cases unique prod.fst sl sl'
  cases unique prod.snd sm sm'
  exact ⟨xl,ym.head⟩

#print axioms IndependentChart.startLockedAtSplit
end IU4102.Native
