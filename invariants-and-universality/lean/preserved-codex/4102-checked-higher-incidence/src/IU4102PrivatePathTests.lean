import IU4102AllIncidences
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



/-- On a limit row this specifies the literal path, with all its
digits. At the bottom the same request specifies the bit cylinder. -/
def PayloadRequest (k d h v : V) : Prop :=
  (lim k → SameWord h v d) ∧
  ∀ n t, n ∈ d → val h n t → (ColumnZero k v n ↔ void t)

def PartTrials (w a L W k i D : V) (Part : V → Prop) : Prop :=
  ∀ s b d h g, s ∈ w → b ∈ w → d ∈ w → maps h d w → maps g d w →
    ∃ m v, m ∈ w ∧ m ∉ b ∧ Siblings w a L W k s m ∧ Part m ∧ rel D k m v ∧
      PayloadRequest k d h v ∧ ReadsUp D i m d g

theorem Written.payload (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a) (ki : succ k i) (ia : i ∈ a) (xd : val p x D)
    (mw : m ∈ w) (dw : d ∈ w) (gh : maps h d w)
    (wr : Written w I z o N k i m d h g x) :
    ∃ v, rel D k m v ∧ PayloadRequest k d h v ∧ ReadsUp D i m d g := by
  obtain ⟨b,mb⟩ := bank.slot ka mw
  obtain ⟨v,mv⟩ := ((chart.space D).mp (typed chart.fn xd).2).cellAt ka mw
  have cell := (chart.cell bank xd mb).mp mv
  have digit (n t : V) (nd : n ∈ d) (nt : val h n t) : TrialDigit w I z o x b n t := by
    obtain ⟨l,pos⟩ := bank.position H hw num ka mw ((omegaOrd H hw).1 d dw n nd)
    exact (pos.digit H hw num bank mb x t).mpr (wr l t ⟨n,nd,.inl ⟨pos,nt⟩⟩)
  refine ⟨v,mv,⟨?_,?_⟩,?_⟩
  · intro lk n t nd
    have stream := cell.atLimit lk
    have one (r : V) (nr : val h n r) := (stream.2 n r).mpr
      ⟨(omegaOrd H hw).1 d dw n nd,digit n r nd nr⟩
    refine ⟨one t,?_⟩
    intro nt
    obtain ⟨r,nr⟩ := total gh nd
    exact unique stream.1 (one r nr) nt ▸ nr
  · intro n t nd nt
    have nw := (omegaOrd H hw).1 d dw n nd
    obtain ⟨l,pos⟩ := bank.position H hw num ka mw nw
    have lt := wr l t ⟨n,nd,.inl ⟨pos,nt⟩⟩
    refine (cell.zero nw).trans ⟨?_,fun zt => ⟨t,digit n t nd nt,zt⟩⟩
    rintro ⟨r,key,zr⟩
    exact unique (typed chart.fn xd).1 ((pos.digit H hw num bank mb x r).mp key) lt ▸ zr
  intro n t nd nt
  obtain ⟨l,pos⟩ := bank.position H hw num ia ((omegaOrd H hw).1 d dw n nd) mw
  exact chart.bit H hw num bank ki xd pos (wr l t ⟨n,nd,.inr ⟨pos,nt⟩⟩)

theorem partTests (H : ZF V) (hw : omega w) (ad : AD w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (ka : k ∈ a) (ki : succ k i) (ia : i ∈ a)
    (Part : V → Prop) (φ : F) (ρ : Nat → V)
    (ev : ∀ m U s, sat φ (push m (push U (push s (push w ρ)))) ↔ Siblings w a L W k s m ∧ Part m)
    (many : ∀ s, s ∈ w → emb (el w) (fun m => InFibre w a L W k s m ∧ Part m)) :
    ∃ T, RealTests w T ∧ ∀ x D, val p x D → Passes w T x → PartTrials w a L W k i D Part := by
  obtain ⟨Z,sel⟩ := rosterTable H w (fun s m => Siblings w a L W k s m ∧ Part m) φ ρ ev
  have ne : k ≠ i := by intro eq; subst i; exact noSelfMem H k (succMem ki)
  obtain ⟨T,gt,run⟩ := incidentTests H hw ad num bank ne Z
  refine ⟨T,gt,?_⟩
  intro x D xd px s b d h g sw bw dw gh gg
  obtain ⟨f,gf,fi⟩ := many s sw
  have av : Available w Z s := availableOfEmb H hw ⟨f,
    graphWiden gf (fun m hm => ⟨hm.1.1,(sel s m sw).mpr ⟨hm.1.1,hm.1.2,hm.2⟩⟩),fi⟩
  obtain ⟨m,mw,hit,mb,wr⟩ := run x (typed chart.fn xd).1 px s b d h g sw av bw dw gh gg
  obtain ⟨sm,mp⟩ := ((sel s m sw).mp hit).2
  obtain ⟨v,mv,req,up⟩ := wr.payload H hw num bank chart ka ki ia xd mw dw gh
  exact ⟨m,v,mw,mb,sm,mp,mv,req,up⟩

end IU4102.Native
