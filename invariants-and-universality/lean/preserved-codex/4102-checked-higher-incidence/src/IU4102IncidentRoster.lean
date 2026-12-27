import IU4102GenericIncident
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



/-- One internal sequence of dense open sets serving all the
internally finite lower and upper requests, indexed by the roster. -/
def RosterExtension (w a i j D : V) (P' : V → V → Prop) : Prop :=
  ∀ s, s ∈ w → emb (el w) (fun m => m ∈ w ∧ P' s m) →
    ∀ b d h g, b ∈ w → d ∈ w → maps h d w → maps g d w →
    ∃ m, m ∈ w ∧ P' s m ∧ m ∉ b ∧ ReadsDown D i m d h ∧ (j ∈ a → ReadsUp D j m d g)

theorem rosterTable (H : ZF V) (w : V) (P' : V → V → Prop) (φ : F) (ρ : Nat → V)
    (ev : ∀ m U s, sat φ (push m (push U (push s (push w ρ)))) ↔ P' s m) :
    ∃ Z, ∀ s m, s ∈ w → (row Z s m ↔ m ∈ w ∧ P' s m) := by
  obtain ⟨Z,gZ,read⟩ := codedGraph (A := el w) (T := fun _ => True) H ⟨w,fun _ => Iff.rfl⟩
    (fun s U => ∀ m, m ∈ U ↔ m ∈ w ∧ P' s m)
    (.all (iffF (.mem 0 1) (both (.mem 0 3) φ))) (push w ρ)
    (by intros; simp only [sat,iffS,andS,ev,push]) (by
      intro s _
      obtain ⟨U,ok⟩ := sep H w (P' s) φ (push w (push s (push w ρ))) (fun m => ev m w s)
      exact ⟨U,trivial,fun V' => ⟨fun h' => ext H fun m => (h' m).trans (ok m).symm,
        fun eq => eq.symm ▸ ok⟩⟩)
  refine ⟨Z,?_⟩
  intro s m sw
  constructor
  · rintro ⟨U,su,mu⟩
    exact (((read s U).mp su).2 m).mp mu
  intro ok
  obtain ⟨U,su⟩ := total gZ sw
  exact ⟨U,su,(((read s U).mp su).2 m).mpr ok⟩

theorem rosterTests (H : ZF V) (hw : omega w) (ad : AD w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (P' : V → V → Prop) (φ : F) (ρ : Nat → V)
    (ev : ∀ m U s, sat φ (push m (push U (push s (push w ρ)))) ↔ P' s m) :
    ∃ T, RealTests w T ∧ ∀ x D, val p x D → Passes w T x → RosterExtension w a i j D P' := by
  obtain ⟨Z,sel⟩ := rosterTable H w P' φ ρ ev
  have ne : i ≠ j := by intro eq; subst i; exact noSelfMem H j (succMem ij)
  obtain ⟨T,gt,rich⟩ := incidentTests H hw ad num bank ne Z
  refine ⟨T,gt,?_⟩
  intro x D xd pass s sw ab b d h g bw dw gh gg
  have av : Available w Z s := by
    obtain ⟨f,gf,fi⟩ := ab
    exact availableOfEmb H hw ⟨f,graphWiden gf (fun m t => ⟨t.1,(sel s m sw).mpr t⟩),fi⟩
  obtain ⟨m,mw,hit,mb,wr⟩ := rich x (typed chart.fn xd).1 pass s b d h g sw av bw dw gh gg
  exact ⟨m,mw,((sel s m sw).mp hit).2,mb,wr.bits H hw num bank chart ki ij ia xd mw dw⟩

theorem RosterExtension.after {P' : V → V → Prop} (rd : RosterExtension w a i j D P') (tail' : RawAfter a D T k)
    (ia : i ∈ a) (ik : i ∉ k) (jk : j ∉ k) : RosterExtension w a i j T P' := by
  intro s sw ab b d h g bw dw gh gg
  obtain ⟨m,mw,sel,mb,down,up⟩ := rd s sw ab b d h g bw dw gh gg
  have bit (r n l : V) (ra : r ∈ a) (rk : r ∉ k) : LinkBit T r n l ↔ LinkBit D r n l :=
    ⟨fun ⟨v,rn,lv⟩ => ⟨v,(tail'.cell ra rk).mpr rn,lv⟩,
     fun ⟨v,rn,lv⟩ => ⟨v,(tail'.cell ra rk).mp rn,lv⟩⟩
  exact ⟨m,mw,sel,mb,fun n v nd nv => (bit i m n ia ik).trans (down n v nd nv),
    fun ja n v nd nv => (bit j n m ja jk).trans (up ja n v nd nv)⟩

end IU4102.Native
