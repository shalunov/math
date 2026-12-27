import IU4102MatchRectangle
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

def BandBound (w I z o N i j b d : V) : Prop :=
  ∃ c, c ∈ w ∧ ∀ t r l, t ∈ d → r ∈ b → IncidentSlot w I z o N i j t r l → l ∈ c

theorem bandBound (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (i j : V)
    (bw : b ∈ w) (dw : d ∈ w) : BandBound w I z o N i j b d := by
  refine stepInduction H hw (BandBound w I z o N i j b)
    (ex (both (.mem 0 2) (.all (.all (.all
      (.imp (.mem 2 4) (.imp (.mem 1 12) (.imp
        (incidentSlotF 5 6 7 8 9 10 11 2 1 0) (.mem 0 3)))))))))
    (push w (push I (push z (push o (push N (push i (push j fun _ => b)))))))
    (by intro; simp only [BandBound,sat,andS,exS,incidentSlotS,push]) ?_ ?_ d dw
  · exact fun x xw zx => ⟨x,xw,fun t _ _ tx => (zx _ tx).elim⟩
  rintro x y _ _ xy ⟨c,cw,old⟩
  obtain ⟨e,ew,new'⟩ := incidentBound H hw num bank i j x bw
  obtain ⟨f,fw,cf,ef⟩ := jointLength H hw cw ew
  refine ⟨f,fw,?_⟩
  intro t r l ty' rb pos
  rcases (xy t).mp ty' with tx|rfl
  · exact cf _ (old _ _ _ tx rb pos)
  exact ef _ (new' _ _ rb pos)

theorem BandFit.initial (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ki : succ k i) (ij : succ i j) (bw : b ∈ w)
    (old : DiagramMove w a L W U D Y) (raw : RawAddressData w a Z)
    (bound : ∀ t r l, t ∈ d → r ∈ b → IncidentSlot w I z o N i j t r l → l ∈ h)
    (free : ∀ t, t ∉ d → ¬ MarkedTarget S U i t) (near : Near w I z o N h Y Z) :
    BandFit k i j c b S U D Z := by
  intro m t sm mt n r rb
  have td : t ∈ d := Classical.byContradiction fun no => free t no ⟨m,sm,mt⟩
  have tw := (old.per.types mt).2.2
  have rw := (omegaOrd H hw).1 b bw r rb
  constructor
  · intro nr _
    obtain ⟨l,pos⟩ := bank.position H hw num (old.per.types mt).1 tw rw
    exact (old.link H ki mt nr).trans
      (near.keepsLink old.target raw bank ki (bound _ _ _ td rb (.inl pos)) pos)
  intro nr
  obtain ⟨l,pos⟩ := bank.position H hw num (old.per.types nr).1 rw tw
  exact (old.link H ij nr mt).trans
    (near.keepsLink old.target raw bank ij (bound _ _ _ td rb (.inr pos)) pos)

end IU4102.Native
