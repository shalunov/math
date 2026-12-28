import IU4102JointRectangle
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

def Capped (k j h r m n : V) : Prop := (r = k ∧ n ∉ h) ∨ (r = j ∧ m ∉ h)

theorem capMask (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (k j h : V) :
    ∃ S : V, ∀ t r m n, CellPosition w I z o N t r m n →
      (t ∈ S ↔ Capped k j h r m n) := by
  obtain ⟨S,read⟩ := sep H w (fun t => ∃ r m n,
    CellPosition w I z o N t r m n ∧ Capped k j h r m n)
    (ex (ex (ex (both (cellPositionF 4 5 6 7 8 3 2 1 0)
      (alt (both (.eq 2 9) (.imp (.mem 0 11) .bot))
           (both (.eq 2 10) (.imp (.mem 1 11) .bot)))))))
    (push w (push I (push z (push o (push N (push k (push j fun _ => h)))))))
    (by intro; simp only [Capped,sat,exS,andS,orS,Not,cellPositionS,push])
  refine ⟨S,fun t r m n pos => ?_⟩
  rw [read]
  constructor
  · rintro ⟨_,r',m',n',pos',ok⟩
    obtain ⟨rfl,rfl,rfl⟩ := pos.fixed num bank pos'
    exact ok
  exact fun ok => ⟨(pos.extent bank).1,r,m,n,pos,ok⟩

def DigitAt (r n x y : V) : Prop :=
  (ColumnZero r x n ↔ ColumnZero r y n) ∧ (lim r → ∀ t, val x n t ↔ val y n t)

theorem PhysicalChart.digitAt (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (xy : val p x Y) (yz : val p y Z)
    (pos : CellPosition w I z o N t r m n) (mx : rel Y r m l) (my' : rel Z r m s)
    (same : ∀ d, val x t d ↔ val y t d) : DigitAt r n l s := by
  obtain ⟨_,ra,mw,_⟩ := pos.extent bank
  obtain ⟨b,mb⟩ := bank.slot ra mw
  have left := (chart.cell bank xy mb).mp mx
  have right' := (chart.cell bank yz mb).mp my'
  have vacant : VacantDigit x t ↔ VacantDigit y t := by simp only [VacantDigit,same]
  exact ⟨(pos.vacant H hw num bank mb left).symm.trans
    (vacant.trans (pos.vacant H hw num bank mb right')),
    fun li d => (pos.pathDigit H hw num bank mb left li d).trans
      ((same d).trans (pos.pathDigit H hw num bank mb right' li d).symm)⟩

end IU4102.Native
