import IU4102IncidentTests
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



def RichIncident (w I z o N i j Z x : V) : Prop :=
  ∀ s b d h g, s ∈ w → Available w Z s → b ∈ w → d ∈ w → maps h d w → maps g d w →
    MeetsRequest w I z o N i j Z s b d h g x

theorem incidentTests (H : ZF V) (hw : omega w) (ad : AD w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ne : i ≠ j) (Z : V) :
    ∃ D, RealTests w D ∧ ∀ x, maps x w w → Passes w D x → RichIncident w I z o N i j Z x := by
  obtain ⟨J,index,ij⟩ := historyIndex H hw ad
  obtain ⟨Y,hY⟩ := graphSpace H w w
  obtain ⟨D,gD,eD⟩ := codedGraph (A := el w)
    (T := fun U => (∀ x, x ∈ U → maps x w w) ∧ RealOpen w U ∧ RealDense w U) H
    ⟨w,fun _ => Iff.rfl⟩ (IncidentSet w I z o N i j J Z) (incidentSetF 2 3 4 5 6 7 8 9 10 1 0)
    (push w (push I (push z (push o (push N (push i (push j (push J (fun _ => Z))))))))) (by intros; simp only [incidentSetS,push]) (by
      intro l _
      obtain ⟨U,e'⟩ := sep H Y (IncidentTest w I z o N i j J Z l)
        (incidentTestF 1 2 3 4 5 6 7 8 9 10 0)
        (push w (push I (push z (push o (push N (push i (push j (push J (push Z (fun _ => l)))))))))) (by intro; simp only [incidentTestS,push])
      have test : IncidentSet w I z o N i j J Z l U := fun x =>
        (e' x).trans (and_congr (hY x) Iff.rfl)
      exact ⟨U,⟨fun x xu => ((test x).mp xu).1,incidentRequirement H hw num bank ne ij test⟩,
        fun V' => ⟨fun h' => ext H fun x => (h' x).trans (test x).symm,fun eq => eq.symm ▸ test⟩⟩)
  refine ⟨D,gD,?_⟩
  intro x _ pass s b d h g sw av bw dw gh gg
  obtain ⟨l,lw,code⟩ := num.request index sw bw dw gh gg
  obtain ⟨U,lU,xU⟩ := pass l lw
  exact ((((eD l U).mp lU).2 x).mp xU).2 s b d h g ⟨code,av,bw,dw,gh,gg⟩

def ReadsDown (D i m d h : V) : Prop :=
  ∀ n v, n ∈ d → val h n v → (LinkBit D i m n ↔ void v)

def ReadsUp (D j m d g : V) : Prop :=
  ∀ n v, n ∈ d → val g n v → (LinkBit D j n m ↔ void v)

theorem PhysicalChart.bit (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (ki : succ k i) (xd : val p x D) (pos : CellPosition w I z o N l i m n)
    (lv : val x l v) : LinkBit D i m n ↔ void v := by
  obtain ⟨_,ia,mw,nw⟩ := pos.extent bank
  obtain ⟨b,mb⟩ := bank.slot ia mw
  have gx := (typed chart.fn xd).1
  have bit : ZeroTrial w I z o x b n ↔ void v := by
    constructor
    · rintro ⟨t,key,zt⟩
      exact unique gx ((pos.digit H hw num bank mb x t).mp key) lv ▸ zt
    exact fun zv => ⟨v,(pos.digit H hw num bank mb x v).mpr lv,zv⟩
  constructor
  · rintro ⟨r,mr,nr⟩
    have mask := ((chart.cell bank xd mb).mp mr).atStep ki
    exact bit.mp (((mask n).mp nr).2)
  intro z'
  have raw := (chart.space D).mp (typed chart.fn xd).2
  obtain ⟨r,ir⟩ := total raw.family ia
  obtain ⟨s,ms⟩ := total (raw.successor i k r ir ki) mw
  have mask := ((chart.cell bank xd mb).mp ⟨r,ir,ms⟩).atStep ki
  exact ⟨s,⟨r,ir,ms⟩,(mask n).mpr ⟨nw,bit.mpr z'⟩⟩

theorem Written.bits (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (xd : val p x D)
    (mw : m ∈ w) (dw : d ∈ w) (wr : Written w I z o N i j m d h g x) :
    ReadsDown D i m d h ∧ (j ∈ a → ReadsUp D j m d g) := by
  constructor
  · intro n v nd nv
    obtain ⟨l,pos⟩ := bank.position H hw num ia mw ((omegaOrd H hw).1 d dw n nd)
    exact chart.bit H hw num bank ki xd pos (wr l v ⟨n,nd,.inl ⟨pos,nv⟩⟩)
  intro ja n v nd nv
  obtain ⟨l,pos⟩ := bank.position H hw num ja ((omegaOrd H hw).1 d dw n nd) mw
  exact chart.bit H hw num bank ij xd pos (wr l v ⟨n,nd,.inr ⟨pos,nv⟩⟩)


end IU4102.Native
