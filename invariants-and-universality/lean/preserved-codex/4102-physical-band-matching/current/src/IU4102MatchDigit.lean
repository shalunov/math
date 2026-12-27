import IU4102MatchReopen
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

/-- All slots of the split row are edited at the same local digit. -/
structure BaseEdit (w a k n v D Y : V) : Prop where
  old : RawAddressData w a D
  edited : RawAddressData w a Y
  other : ∀ h, h ∈ a → h ≠ k → ∀ f, val D h f ↔ val Y h f
  setBit : ∀ m x, rel Y k m x → (ColumnZero k x n ↔ void v)
  kept : ∀ m x y, rel D k m x → rel Y k m y → ∀ l, l ∈ w → l ≠ n →
    (ColumnZero k x l ↔ ColumnZero k y l)

theorem editDigits (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (k n : V)
    (gx : maps x w w) (vw : v ∈ w) :
    ∃ y, maps y w w ∧ ∀ j i m l, CellPosition w I z o N j i m l →
      (i = k → l = n → val y j v) ∧ (i ≠ k ∨ l ≠ n → ∀ q, val x j q ↔ val y j q) := by
  obtain ⟨A,read⟩ := sep H w (fun j => ¬ ∃ m, CellPosition w I z o N j k m n)
    (.imp (ex (cellPositionF 2 3 4 5 6 1 7 0 8)) .bot)
    (push w (push I (push z (push o (push N (push k fun _ => n))))))
    (by intro j; simp only [sat,exS,cellPositionS,push,Not])
  obtain ⟨c,gc,cv⟩ := constantGraph H (A := el w) (B := el w) ⟨w,fun _ => Iff.rfl⟩ (c := v) vw
  obtain ⟨y,gy,write⟩ := fixedHead H gx A gc
  have mark := ((write y).mpr rfl).2
  refine ⟨y,gy,?_⟩
  intro j i m l pos
  have jw := (pos.extent bank).1
  constructor
  · rintro rfl rfl
    exact (mark j v).mpr (.inr ⟨fun ja => ((read j).mp ja).2 ⟨m,pos⟩,
      (cv j v).mpr ⟨jw,rfl⟩⟩)
  intro away q
  have ja : j ∈ A := by
    refine (read j).mpr ⟨jw,?_⟩
    rintro ⟨_,pos'⟩
    obtain ⟨ik,_,ln⟩ := pos.fixed num bank pos'
    exact away.elim (fun h => h ik) (fun h => h ln)
  rw [mark]
  exact ⟨fun z => .inl ⟨ja,z⟩,fun z => z.elim And.right (fun h => (h.1 ja).elim)⟩

end IU4102.Native
