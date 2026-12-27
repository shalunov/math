import IU4102WindowRevision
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



def MarkBank (w a L W S : V) : Prop :=
  ParentsClosed w a L W S ∧ ∃ b, b ∈ w ∧ ∀ i, BoundsAt S i b

def IncludesMarks (S T : V) : Prop := ∀ i m, row S i m → row T i m

def markBankF (w a L W S : Nat) : F :=
  both (.all (.all (.all (.all (.imp (rowF (S+4) 3 2)
    (.imp (physicalParentF (w+4) (a+4) (L+4) (W+4) 3 2 1 0) (rowF (S+4) 1 0)))))))
    (ex (both (.mem 0 (w+1)) (.all (.all (.imp (rowF (S+3) 1 0) (.mem 0 2))))))

theorem markBankS (env : Nat → V) (w a L W S : Nat) :
    sat (markBankF w a L W S) env ↔ MarkBank (env w) (env a) (env L) (env W) (env S) := by
  simp only [markBankF,MarkBank,ParentsClosed,BoundsAt,andS,exS,sat,rowS,physicalParentS,push]

def includesMarksF (S T : Nat) : F := .all (.all (.imp (rowF (S+2) 1 0) (rowF (T+2) 1 0)))

theorem includesMarksS (env : Nat → V) (S T : Nat) :
    sat (includesMarksF S T) env ↔ IncludesMarks (env S) (env T) := by
  simp only [includesMarksF,IncludesMarks,sat,rowS,push]

theorem IncludesMarks.chain (h₀ : IncludesMarks S T) (h₁ : IncludesMarks T D) :
    IncludesMarks S D := fun _ _ sm => h₁ _ _ (h₀ _ _ sm)

theorem MarkBank.add (H : ZF V) (hw : omega w) (bounded : MarkBank w a L W S)
    (mw : m ∈ w) (allParents : ∀ j n, PhysicalParent w a L W i m j n → row S j n) :
    ∃ T, MarkBank w a L W T ∧ IncludesMarks S T ∧ row T i m := by
  obtain ⟨r,sing⟩ := H.2.2.2.1 m m
  obtain ⟨p,pp⟩ := pairExists H i r
  obtain ⟨q,qp⟩ := H.2.2.2.1 p p
  obtain ⟨T,un⟩ := unionOfTwo H S q
  have inc : IncludesMarks S T := by
    rintro j n ⟨b,⟨v,vs,pv⟩,nb⟩
    exact ⟨b,⟨v,(un v).mpr (.inl vs),pv⟩,nb⟩
  have cases' : ∀ j n, row T j n → row S j n ∨ (j = i ∧ n = m) := by
    rintro j n ⟨b,⟨v,vt,pv⟩,nb⟩
    rcases (un v).mp vt with vs|vq
    · exact .inl ⟨b,⟨v,vs,pv⟩,nb⟩
    have eq := ((qp v).mp vq).elim id id
    subst v
    obtain ⟨rfl,rfl⟩ := pairInj pv pp
    exact .inr ⟨rfl,((sing n).mp nb).elim id id⟩
  refine ⟨T,⟨?_,?_⟩,inc,⟨r,⟨p,(un p).mpr (.inr ((qp p).mpr (.inl rfl))),pp⟩,
    (sing m).mpr (.inl rfl)⟩⟩
  · intro j n k l jn par
    apply inc
    rcases cases' j n jn with old|⟨rfl,rfl⟩
    · exact bounded.1 j n k l old par
    exact allParents k l par
  obtain ⟨b,bw,bnd⟩ := bounded.2
  obtain ⟨n,nw,mn⟩ := hw.1.2 _ mw
  obtain ⟨d,dw,bd,nd⟩ := jointLength H hw bw nw
  refine ⟨d,dw,?_⟩
  intro j l jl
  rcases cases' j l jl with old|⟨rfl,rfl⟩
  · exact bd _ (bnd _ _ old)
  exact nd _ (succMem mn)

end IU4102.Native
