import IU4102CodeMotion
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


def WordControl (w p x y k : V) : Prop :=
  ∃ d, d ∈ w ∧ ∀ s t, val p s t → SameWord x s d → SameWord y t k

def wordControlF (w p x y k : Nat) : F :=
  ex (both (.mem 0 (w+1)) (.all (.all (.imp (valF (p+3) 1 0)
    (.imp (internalSameWordF (x+3) 1 2) (internalSameWordF (y+3) 0 (k+3)))))))

theorem wordControlS (s : Nat → V) (w p x y k : Nat) :
    sat (wordControlF w p x y k) s ↔
      WordControl (s w) (s p) (s x) (s y) (s k) := by
  simp only [wordControlF,WordControl,exS,andS,sat,valS,internalSameWordS,push]

theorem controlByDigits (H : ZF V) (hw : omega w)
    (one : ∀ i, i ∈ w → ∃ d, d ∈ w ∧ ∀ s t, val p s t → SameWord x s d →
      ∀ v, val y i v ↔ val t i v) (kw : k ∈ w) :
    WordControl w p x y k := by
  refine stepInduction H hw (WordControl w p x y) (wordControlF 1 2 3 4 0)
    (push w (push p (push x fun _ => y))) (by intro; simp only [wordControlS,push]) ?_ ?_ k kw
  · exact fun i iw zi => ⟨i,iw,fun _ _ _ _ n _ ni => (zi n ni).elim⟩
  rintro i j iw _ ij ⟨b,bw,prev⟩
  obtain ⟨d,dw,read⟩ := one i iw
  obtain ⟨l,lw,bl,dl⟩ := jointLength H hw bw dw
  refine ⟨l,lw,?_⟩
  intro s t st eq n v nj
  rcases (ij n).mp nj with ni|rfl
  · exact prev s t st (eq.cut bl) n v ni
  exact read s t st (eq.cut dl) v

theorem trialContinuous (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bw : b ∈ w)
    (col : TrialStream w I z o x b y) (kw : k ∈ w) :
    ∃ d, d ∈ w ∧ ∀ s t, maps s w w → TrialStream w I z o s b t →
      SameWord x s d → SameWord y t k := by
  obtain ⟨p,_,read⟩ := codedGraph (A := RealStream w) (T := RealStream w) H
    (graphSpace H w w) (fun u v => TrialStream w I z o u b v)
    (trialStreamF 2 3 4 5 1 6 0) (push w (push I (push z (push o fun _ => b))))
    (by intros; simp only [trialStreamS,push]) (fun _ gu => trialStream H hw num gu bw)
  have one (i : V) (iw : i ∈ w) : ∃ d, d ∈ w ∧ ∀ s t, val p s t → SameWord x s d →
      ∀ v, val y i v ↔ val t i v := by
    obtain ⟨j,jw,first⟩ := firstNumber H hw num bw iw
    obtain ⟨l,lw,jl⟩ := hw.1.2 j jw
    refine ⟨l,lw,?_⟩
    intro s t st eq v
    have digit (u : V) : TrialDigit w I z o u b i v ↔ val u j v := by
      refine ⟨?_,fun h' => ⟨j,(first j).mpr rfl,h'⟩⟩
      rintro ⟨n,kn,nv⟩
      exact ((first n).mp kn) ▸ nv
    exact (col.2 i v).trans ((and_congr Iff.rfl
      ((digit x).trans ((eq j v (succMem jl)).trans (digit s).symm))).trans
      (((read s t).mp st).2.2 i v).symm)
  obtain ⟨d,dw,go⟩ := controlByDigits H hw one kw
  exact ⟨d,dw,fun s t gs st => go s t ((read s t).mpr ⟨gs,st⟩)⟩


end IU4102.Native
