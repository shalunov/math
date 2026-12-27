import IU4102FusionConditioned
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



/-- A single finite two-neighbour request in any infinite supply. -/
theorem PartTrials.fork (H : ZF V) (hw : omega w) {Part : V → Prop}
    (trials : PartTrials w a L W k i D Part)
    (mw : m ∈ w) (nw : n ∈ w) (ne : m ≠ n) (bw : b ∈ w) :
    ∃ l, l ∈ w ∧ l ∉ b ∧ Part l ∧ LinkBit D i m l ∧ ¬ LinkBit D i n l := by
  obtain ⟨z,zw,zz⟩ := hw.1.1
  obtain ⟨o,ow,zo⟩ := hw.1.2 _ zw
  obtain ⟨e,ew,me⟩ := hw.1.2 _ mw
  obtain ⟨f',fw,nf⟩ := hw.1.2 _ nw
  obtain ⟨d,dw,md,nd⟩ := jointLength H hw ew fw
  have md' := md _ (succMem me)
  have nd' := nd _ (succMem nf)
  obtain ⟨h,gh,read⟩ := constantGraph H (A := el w) (B := el w) ⟨w,fun _ => Iff.rfl⟩ (c := z) zw
  obtain ⟨g,gg,no,eq⟩ := changeDigit H gh nw ow
  obtain ⟨f,pf⟩ := pastExists H g d
  have gf := pastMaps gg ((omegaOrd H hw).1 d dw) pf
  obtain ⟨l,_,lw,lb,_,part,_,_,up⟩ := trials z b d f f zw bw dw gf gf
  have mz := (eq m ne z).mp ((read m z).mpr ⟨mw,rfl⟩)
  exact ⟨l,lw,lb,part,(up _ _ md' ((valPast pf).mpr ⟨md',mz⟩)).mpr zz,
    fun bad => (up _ _ nd' ((valPast pf).mpr ⟨nd',no⟩)).mp bad _ (succMem zo)⟩

def TraceSplit (w i c D m n : V) : Prop :=
  ∃ l, l ∈ w ∧ Incident c l ∧ LinkBit D i m l ∧ ¬ LinkBit D i n l

def TraceDistinct (w i c D : V) : Prop :=
  ∀ m n, m ∈ w → n ∈ w → m ≠ n → TraceSplit w i c D m n

theorem PartTrials.distinct (H : ZF V) (hw : omega w)
    (trial : PartTrials w a L W k i D (Incident c)) : TraceDistinct w i c D := by
  intro m n mw nw ne
  obtain ⟨l,lw,_,inc,bits⟩ := trial.fork H hw mw nw ne mw
  exact ⟨l,lw,inc,bits⟩

theorem ClassLabels.repeated (H : ZF V) (hw : omega w)
    (classes : ClassLabels w a L W i p True) :
    ∃ m n, m ∈ w ∧ n ∈ w ∧ m ≠ n ∧ InGroup p m n := by
  obtain ⟨z,zw,_⟩ := hw.1.1
  obtain ⟨o,ow,zo⟩ := hw.1.2 _ zw
  obtain ⟨f,gf,single⟩ := classes.many trivial z zw
  obtain ⟨m,zm⟩ := total gf zw
  obtain ⟨n,on'⟩ := total gf ow
  have same : InGroup p m n := ⟨z,(typed gf zm).2,(typed gf on').2⟩
  obtain ⟨mw,nw⟩ := same.types classes m n
  refine ⟨m,n,mw,nw,?_,same⟩
  intro eq
  subst n
  have eq' := single _ _ _ zm on'
  exact noSelfMem H _ (eq' ▸ succMem zo)


end IU4102.Native
