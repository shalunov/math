import IU4102FreshTrial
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

theorem trialRequirement (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (jw : j ∈ w) (test : TrialSet w I z o j U) : RealOpen w U ∧ RealDense w U := by
  obtain ⟨m,l,mw,lw,code⟩ := num.decode j jw
  have ok {x : V} (gx : maps x w w) (h' : m ≠ l → OppositeDigits w I z o x m l) : x ∈ U := by
    refine (test x).mpr ⟨gx,?_⟩
    intro m' l' c
    obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ code c
    exact h'
  constructor
  · intro x xu
    by_cases ne : m ≠ l
    · obtain ⟨k,kw,stay⟩ := trialOpen H hw (((test x).mp xu).2 m l code ne)
      exact ⟨k,kw,fun y gy word => ok gy fun _ => stay y word⟩
    exact ⟨j,jw,fun _ gy _ => ok gy fun h' => (ne h').elim⟩
  · intro x k gx kw
    by_cases ne : m ≠ l
    · obtain ⟨y,gy,word,yes⟩ := freshTrial H hw num gx kw mw lw ne
      exact ⟨y,gy,word,ok gy fun _ => yes⟩
    exact ⟨x,gx,SameWord.refl x k,ok gx fun h' => (ne h').elim⟩

theorem trialTests (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) :
    ∃ D, RealTests w D ∧ ∀ x, maps x w w → (Passes w D x ↔ FreeColumns w I z o x) := by
  obtain ⟨X,hX⟩ := graphSpace H w w
  obtain ⟨D,gD,eD⟩ := codedGraph (A := el w)
    (T := fun U => (∀ x, x ∈ U → maps x w w) ∧ RealOpen w U ∧ RealDense w U) H
    ⟨w,fun _ => Iff.rfl⟩ (TrialSet w I z o) (trialSetF 2 3 4 5 1 0)
    (push w (push I (push z fun _ => o))) (by intros; simp only [trialSetS,push])
    (by
      intro j jw
      obtain ⟨U,e⟩ := sep H X (TrialTest w I z o j) (trialTestF 1 2 3 4 5 0)
        (push w (push I (push z (push o fun _ => j)))) (by intro; simp only [trialTestS,push])
      have test : TrialSet w I z o j U := fun x => (e x).trans (and_congr (hX x) Iff.rfl)
      exact ⟨U,⟨fun x xu => ((test x).mp xu).1,trialRequirement H hw num jw test⟩,
        fun V' => ⟨fun h' => ext H fun x => (h' x).trans (test x).symm,fun eq => eq.symm ▸ test⟩⟩)
  refine ⟨D,gD,?_⟩
  intro x gx
  constructor
  · intro pass m l mw lw ne
    obtain ⟨j,jw,code⟩ := num.encode m l mw lw
    obtain ⟨U,jU,xU⟩ := pass j jw
    exact ((((eD j U).mp jU).2 x).mp xU).2 m l code ne
  · intro cols j jw
    obtain ⟨U,jU⟩ := total gD jw
    refine ⟨U,jU,(((eD j U).mp jU).2 x).mpr ⟨gx,?_⟩⟩
    intro m l code ne
    obtain ⟨m',l',mw,lw,c'⟩ := num.decode j jw
    obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ code c'
    exact cols m l mw lw ne


end IU4102.Native
