import IU4102ReferenceAgreement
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


def VacantDigit (x j : V) : Prop :=
  ∃ u, val x j u ∧ void u

def vacantDigitF (x j : Nat) : F :=
  ex (both (valF (x+1) (j+1) 0) (voidF 0))

theorem vacantDigitS (s : Nat → V) (x j : Nat) :
    sat (vacantDigitF x j) s ↔
      VacantDigit (s x) (s j) := by
  simp only [vacantDigitF,VacantDigit,exS,andS,valS,voidS,push]

def DigitProfile (w I z o N x y j : V) : Prop :=
  ∀ i m n, CellPosition w I z o N j i m n →
    ((VacantDigit x j ↔ VacantDigit y j) ∧ (lim i → ∀ d, val x j d ↔ val y j d))

def digitProfileF (w I z o N x y j : Nat) : F :=
  .all (.all (.all (.imp (cellPositionF (w+3) (I+3) (z+3) (o+3) (N+3) (j+3) 2 1 0)
    (both (iffF (vacantDigitF (x+3) (j+3)) (vacantDigitF (y+3) (j+3)))
      (.imp (limF 2) (.all (iffF (valF (x+4) (j+4) 0) (valF (y+4) (j+4) 0))))))))

theorem digitProfileS (s : Nat → V) (w I z o N x y j : Nat) :
    sat (digitProfileF w I z o N x y j) s ↔
      DigitProfile (s w) (s I) (s z) (s o) (s N) (s x) (s y) (s j) := by
  simp only [digitProfileF,DigitProfile,sat,cellPositionS,andS,iffS,vacantDigitS,limS,valS,push]

theorem DigitProfile.refl (w I z o N x j : V) : DigitProfile w I z o N x x j :=
  fun _ _ _ _ => ⟨Iff.rfl,fun _ _ => Iff.rfl⟩

theorem DigitProfile.symm (h' : DigitProfile w I z o N x y j) : DigitProfile w I z o N y x j :=
  fun i m n v' => ⟨(h' i m n v').1.symm,fun li d => ((h' i m n v').2 li d).symm⟩

theorem DigitProfile.trans (l : DigitProfile w I z o N x y j) (r' : DigitProfile w I z o N y t j) :
    DigitProfile w I z o N x t j :=
  fun i m n v' => ⟨(l i m n v').1.trans (r' i m n v').1,
    fun li d => ((l i m n v').2 li d).trans ((r' i m n v').2 li d)⟩

theorem digitProfileOfVal (eq : ∀ d, val x j d ↔ val y j d) :
    DigitProfile w I z o N x y j := fun _ _ _ _ =>
  ⟨⟨fun ⟨v,xv,zv⟩ => ⟨v,(eq v).mp xv,zv⟩,fun ⟨v,yv,zv⟩ => ⟨v,(eq v).mpr yv,zv⟩⟩,fun _ => eq⟩

theorem CellPosition.vacant (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (pos : CellPosition w I z o N j i m n) (mb : rel N i m b)
    (cell : TrialCell w I z o x i b v) :
    VacantDigit x j ↔ ColumnZero i v n := by
  refine Iff.trans ?_ (cell.zero pos.1).symm
  exact ⟨fun ⟨u,ju,zu⟩ => ⟨u,(pos.digit H hw num bank mb x u).mpr ju,zu⟩,
    fun ⟨u,du,zu⟩ => ⟨u,(pos.digit H hw num bank mb x u).mp du,zu⟩⟩

theorem CellPosition.pathDigit (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (pos : CellPosition w I z o N j i m n) (mb : rel N i m b)
    (cell : TrialCell w I z o x i b v) (li : lim i) (t : V) :
    val v n t ↔ val x j t :=
  ((cell.atLimit li).2 n t).trans ((and_iff_right pos.1).trans (pos.digit H hw num bank mb x t))

theorem PhysicalChart.profile (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (xd : val p x D) (yd : val p y D) (j : V) :
    DigitProfile w I z o N x y j := by
  intro i m n pos
  obtain ⟨_,ia,mw,_⟩ := pos.extent bank
  obtain ⟨v,mv⟩ := ((chart.space D).mp (typed chart.fn xd).2).cellAt ia mw
  obtain ⟨b,mb⟩ := bank.slot ia mw
  have l := (chart.cell bank xd mb).mp mv
  have r' := (chart.cell bank yd mb).mp mv
  exact ⟨(pos.vacant H hw num bank mb l).trans (pos.vacant H hw num bank mb r').symm,
    fun li t => (pos.pathDigit H hw num bank mb l li t).symm.trans
      (pos.pathDigit H hw num bank mb r' li t)⟩


end IU4102.Native
