import IU4102MatchClosed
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


def HoldsSlots (N S U d : V) : Prop :=
  ∀ i m b, rel N i m b → b ∈ d → BothWays S U i m m

def holdsSlotsF (N S U d : Nat) : F :=
  .all (.all (.all (.imp (relF (N+3) 2 1 0) (.imp (.mem 0 (d+3))
    (both (rowF (S+3) 2 1) (ex (both (rowF (S+4) 3 0) (relF (U+4) 3 0 2))))))))

theorem holdsSlotsS (s : Nat → V) (N S U d : Nat) :
    sat (holdsSlotsF N S U d) s ↔ HoldsSlots (s N) (s S) (s U) (s d) := by
  simp only [holdsSlotsF,HoldsSlots,BothWays,MarkedTarget,sat,andS,relS,rowS,exS,push]

theorem MarkBank.holdSlots (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (old : MarkBank w a L W S) (act : TreeAction w a L W U) (dw : d ∈ w) :
    ∃ T, MarkBank w a L W T ∧ IncludesMarks S T ∧ HoldsSlots N T U d := by
  refine stepInduction H trees.nats (fun d =>
    ∃ T, MarkBank w a L W T ∧ IncludesMarks S T ∧ HoldsSlots N T U d)
    (ex (both (markBankF 2 3 4 5 0) (both (includesMarksF 6 0) (holdsSlotsF 7 0 8 1))))
    (push w (push a (push L (push W (push S (push N (fun _ => U)))))))
    (by intro; simp only [exS,andS,markBankS,includesMarksS,holdsSlotsS,push]) ?_ ?_ d dw
  · intro h _ zh
    exact ⟨S,old,fun _ _ p => p,fun _ _ _ _ bh => (zh _ bh).elim⟩
  rintro b c _ _ bc ⟨T,mt,inc,lock⟩
  by_cases occ : ∃ i m, rel N i m b
  · obtain ⟨i,m,mb⟩ := occ
    obtain ⟨ia,mw,_⟩ := bank.typeOf mb
    obtain ⟨T',ok,more,both'⟩ := mt.track H trees act ia mw mw
    have gr : Grows w a L W T U T' U := ⟨ok,act,more,fun _ _ _ _ x => x⟩
    refine ⟨T',ok,inc.chain more,?_⟩
    intro j n x nx xc
    rcases (bc _).mp xc with xb|rfl
    · exact gr.bothWays (lock _ _ _ nx xb)
    obtain ⟨rfl,rfl⟩ := bank.distinct num mb nx
    exact both'
  refine ⟨T,mt,inc,?_⟩
  intro j n x nx xc
  rcases (bc _).mp xc with xb|rfl
  · exact lock _ _ _ nx xb
  exact (occ ⟨j,n,nx⟩).elim

theorem Tape.stable
    (old : Tape w N U x) (new' : Tape w N U' y) (dw : sub d w)
    (keep : ∀ i m b n, rel N i m b → b ∈ d → rel U i m n → rel U' i m n) :
    SameWord x y d := by
  intro b n bd
  obtain ⟨l,bl⟩ := total old.1 (dw b bd)
  have eq : val y b l := by
    refine (new'.2 b l).mpr ⟨dw _ bd,?_⟩
    rcases ((old.2 _ _).mp bl).2 with ⟨i,m,mb,ml⟩|none
    · exact .inl ⟨i,m,mb,keep _ _ _ _ mb bd ml⟩
    exact .inr none
  exact ⟨fun bn => unique old.1 bl bn ▸ eq,fun bn => unique new'.1 eq bn ▸ bl⟩


end IU4102.Native
