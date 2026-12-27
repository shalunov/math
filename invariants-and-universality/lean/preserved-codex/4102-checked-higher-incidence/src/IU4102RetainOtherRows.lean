import IU4102PairedSections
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



def OffRank (w I z o N k S : V) : Prop :=
  ∀ i j m n, CellPosition w I z o N j i m n → (j ∈ S ↔ i ≠ k)

theorem offRank (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (k : V) :
    ∃ S, OffRank w I z o N k S := by
  obtain ⟨S,hs⟩ := sep H w (fun j => ¬ ∃ m n, CellPosition w I z o N j k m n)
    (.imp (ex (ex (cellPositionF 3 4 5 6 7 2 8 1 0))) .bot)
    (push w (push I (push z (push o (push N (fun _ => k))))))
    (by intro; simp only [sat,Not,exS,cellPositionS,push])
  refine ⟨S,?_⟩
  intro i j m n pos
  refine (hs j).trans ⟨fun h' eq => h'.2 ⟨m,n,eq ▸ pos⟩,fun ne => ⟨(pos.extent bank).1,?_⟩⟩
  rintro ⟨m',n',other⟩
  exact ne (pos.fixed num bank other).1

theorem AlignedDigits.insert (align : AlignedDigits w I z o N k h y b)
    (off : OffRank w I z o N k S) (join : FixedHead w x S y l) :
    AlignedDigits w I z o N k h l b := by
  rintro i j ⟨m,n,d,pos,md,dn⟩ r
  have out : i ∉ S := fun h' => (off k i m n pos).mp h' rfl
  exact (join.tail out r).trans (align i j ⟨m,n,d,pos,md,dn⟩ r)

theorem PhysicalChart.offRank (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (off : OffRank w I z o N k S)
    (xd : val p x D) (lt : val p l T) (join : FixedHead w x S y l)
    (ia : i ∈ a) (ne : i ≠ k) : ∀ f, val D i f ↔ val T i f := by
  apply chart.retain H hw num bank xd lt ia
  exact fun j m n d pos => join.head j d ((off i j m n pos).mpr ne)

theorem PhysicalChart.installed (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (off : OffRank w I z o N k S)
    (ch : SplitChart w I z o a D k h X u) (ka : k ∈ a)
    (xd : val p x D) (lt : val p l T) (join : FixedHead w x S y l)
    (align : AlignedDigits w I z o N k h y b) (bx : val u b x₀) : T = x₀ := by
  have rt := (chart.space T).mp (typed chart.fn lt).2
  have rx := (chart.space x₀).mp (typed ch.chart bx).2
  apply graphValUnique H rt.family rx.family
  intro i f
  by_cases ia : i ∈ a
  · by_cases ne : i = k
    · subst i
      exact (align.insert off join).atRank H hw num bank chart ch ka lt bx f
    exact (chart.offRank H hw num bank off xd lt join ia ne f).symm.trans (ch.away bx ne f)
  exact iff_of_false (fun h' => ia (typed rt.family h').1) (fun h' => ia (typed rx.family h').1)

end IU4102.Native
