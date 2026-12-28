import IU4102NativeParentGap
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


theorem MarkBank.addLowerOnly (H : ZF V) (trees : AddressTrees w a L W)
    (ok : ord k) (big : MarkBank w a L W T) (small : MarkBank w a L W S)
    (inc : IncludesMarks S T) :
    ∃ R, MarkBank w a L W R ∧ IncludesMarks S R ∧
      ∀ j m, row R j m ↔ row S j m ∨ (j ∈ k ∧ row T j m) := by
  obtain ⟨F',filter⟩ := sep H T (fun p => ∃ j r, j ∈ k ∧ pair p j r)
    (ex (ex (both (.mem 1 3) (pairF 2 1 0)))) (fun _ => k)
    (by intro; simp only [exS,andS,sat,pairS,push])
  obtain ⟨R,un⟩ := unionOfTwo H S F'
  have spec (j m : V) : row R j m ↔ row S j m ∨ (j ∈ k ∧ row T j m) := by
    constructor
    · rintro ⟨b,⟨p,pr,pj⟩,mb⟩
      rcases (un p).mp pr with ps|pf
      · exact .inl ⟨b,⟨p,ps,pj⟩,mb⟩
      obtain ⟨pt,l,d,lk,pl⟩ := (filter p).mp pf
      obtain ⟨rfl,rfl⟩ := pairInj pj pl
      exact .inr ⟨lk,b,⟨p,pt,pj⟩,mb⟩
    rintro (⟨b,⟨p,ps,pj⟩,mb⟩|⟨jk,b,⟨p,pt,pj⟩,mb⟩)
    · exact ⟨b,⟨p,(un p).mpr (.inl ps),pj⟩,mb⟩
    exact ⟨b,⟨p,(un p).mpr (.inr ((filter p).mpr ⟨pt,j,b,jk,pj⟩)),pj⟩,mb⟩
  refine ⟨R,⟨?_,?_⟩,fun j m jm => (spec _ _).mpr (.inl jm),spec⟩
  · intro j m l n jm par
    rcases (spec _ _).mp jm with js|⟨jk,jt⟩
    · exact (spec _ _).mpr (.inl (small.1 _ _ _ _ js par))
    exact (spec _ _).mpr (.inr ⟨ok.1 _ jk _ (trees.parentType par).1,big.1 _ _ _ _ jt par⟩)
  obtain ⟨b,bw,bound⟩ := big.2
  refine ⟨b,bw,fun j m jm => bound j m ?_⟩
  exact ((spec _ _).mp jm).elim (inc j m) And.right

theorem MarkBank.prepareActiveParent (H : ZF V) (trees : AddressTrees w a L W)
    (ok : ord k) (ka : sub k a)
    (marks : MarkBank w a L W S)
    (low : ∀ j n, PhysicalParent w a L W i m j n → j ∈ k) :
    ∃ T, MarkBank w a L W T ∧ IncludesMarks S T ∧
      (∀ j n, j ∉ k → (row S j n ↔ row T j n)) ∧
      ∀ j n, PhysicalParent w a L W i m j n → row T j n := by
  by_cases hit : ∃ j n, PhysicalParent w a L W i m j n
  · obtain ⟨j,n,par⟩ := hit
    obtain ⟨Q,mb,inc,jn⟩ := marks.closeSlot H trees (ka _ (low _ _ par)) n (trees.parentType par).2.1
    obtain ⟨T,mt,st,read⟩ := MarkBank.addLowerOnly H trees ok mb marks inc
    refine ⟨T,mt,st,?_,?_⟩
    · intro j n jk
      exact (or_iff_left (fun h : j ∈ k ∧ row Q j n => jk h.1)).symm.trans (read j n).symm
    intro l b p'
    obtain ⟨rfl,rfl⟩ := physicalParentUnique H trees.nats trees.ladders trees.spaced trees.words par p'
    exact (read _ _).mpr (.inr ⟨low _ _ par,jn⟩)
  exact ⟨S,marks,fun _ _ h => h,fun _ _ _ => Iff.rfl,
    fun j n par => (hit ⟨j,n,par⟩).elim⟩

#print axioms MarkBank.prepareActiveParent
end IU4102.Native
