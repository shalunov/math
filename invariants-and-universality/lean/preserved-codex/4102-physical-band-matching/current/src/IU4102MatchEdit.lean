import IU4102MatchDigit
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

theorem PhysicalChart.editBase (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (dx : D ∈ X)
    (ka : k ∈ a) (vw : v ∈ w) (nw : n ∈ w)
    (bound : ∀ j i m l, j ∈ d → CellPosition w I z o N j i m l → m ∈ n ∧ l ∈ n) :
    ∃ Y, Y ∈ X ∧ Near w I z o N d D Y ∧ BaseEdit w a k n v D Y := by
  obtain ⟨x,xd⟩ := chart.onto H hw num bank _ dx
  obtain ⟨y,gy,ed⟩ := editDigits H num bank k n (typed chart.fn xd).1 vw
  obtain ⟨Y,yy⟩ := total chart.fn gy
  have yx := (typed chart.fn yy).2
  refine ⟨Y,yx,?_,(chart.space _).mp dx,(chart.space _).mp yx,?_,?_,?_⟩
  · apply (chart.near H hw num bank xd yy d).mpr
    intro j jd i m l pos
    have ln := (bound j i m l jd pos).2
    exact digitProfileOfVal ((ed _ _ _ _ pos).2 (.inr (fun h => noSelfMem H n (h ▸ ln))))
      i m l pos
  · intro h ha hk
    exact chart.retain H hw num bank xd yy ha fun _ _ _ q pos =>
      (ed _ _ _ _ pos).2 (.inl hk) q
  · intro m u mu
    obtain ⟨f,kf,fu⟩ := mu
    have raw := (chart.space _).mp yx
    obtain ⟨j,pos⟩ := bank.position H hw num ka (typed (raw.roster kf) fu).1 nw
    obtain ⟨b,mb,_⟩ := pos.2
    have jv := (ed _ _ _ _ pos).1 rfl rfl
    have vac := pos.vacant H hw num bank mb ((chart.cell bank yy mb).mp ⟨f,kf,fu⟩)
    refine vac.symm.trans ⟨?_,fun zv => ⟨v,jv,zv⟩⟩
    rintro ⟨r,jr,zr⟩
    exact unique gy jr jv ▸ zr
  intro m u t mu mt l lw ln
  obtain ⟨f,kf,fu⟩ := mu
  have raw := (chart.space _).mp dx
  obtain ⟨j,pos⟩ := bank.position H hw num ka (typed (raw.roster kf) fu).1 lw
  obtain ⟨b,mb,_⟩ := pos.2
  have left := pos.vacant H hw num bank mb ((chart.cell bank xd mb).mp ⟨f,kf,fu⟩)
  have right' := pos.vacant H hw num bank mb ((chart.cell bank yy mb).mp mt)
  exact left.symm.trans (((digitProfileOfVal ((ed _ _ _ _ pos).2 (.inr ln)) _ _ _ pos).1).trans right')

end IU4102.Native
