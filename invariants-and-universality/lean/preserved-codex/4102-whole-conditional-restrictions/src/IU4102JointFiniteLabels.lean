import IU4102JointDigitMotion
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

def FiniteLabels (w h π : V) : Prop :=
  SlotPermutation w π ∧ ∀ m n, val π m n ↔
    val h m n ∨ ((¬ ∃ j, val h m j) ∧ m ∈ w ∧ m = n)

def finiteLabelsF (w h π : Nat) : F :=
  both (permutationF w π) (.all (.all (iffF (valF (π+2) 1 0)
    (alt (valF (h+2) 1 0) (both (.imp (ex (valF (h+3) 2 0)) .bot)
      (both (.mem 1 (w+2)) (.eq 1 0)))))))

def digitMotionF (w I z o π f : Nat) : F :=
  both (mapsF f w w) (.all (.all (iffF (valF (f+2) 1 0)
    (both (.mem 1 (w+2)) (rerouteF (w+2) (I+2) (z+2) (o+2) (π+2) 1 0)))))

def RelabelRequest (w I z o J n t f : V) : Prop :=
  ∃ d h π, PairNumber I z o n d t ∧ val J h d ∧ FiniteLabels w h π ∧ DigitMotion w I z o π f

def relabelRequestF (w I z o J n t f : Nat) : F :=
  ex (ex (ex (both (rosterNumberF (I+3) (z+3) (o+3) (n+3) 2 (t+3))
    (both (valF (J+3) 1 2)
      (both (finiteLabelsF (w+3) 1 0) (digitMotionF (w+3) (I+3) (z+3) (o+3) 0 (f+3)))))))

theorem relabelRequestS (ρ : Nat → V) (w I z o J n t f : Nat) :
    sat (relabelRequestF w I z o J n t f) ρ ↔
      RelabelRequest (ρ w) (ρ I) (ρ z) (ρ o) (ρ J) (ρ n) (ρ t) (ρ f) := by
  simp only [relabelRequestF,RelabelRequest,digitMotionF,DigitMotion,finiteLabelsF,
    FiniteLabels,exS,rosterNumberS,andS,permutationS,sat,mapsS,valS,iffS,rerouteS,orS,Not,push]

theorem RelabelRequest.uniqueAt (H : ZF V) (num : PairNumbering w I z o) (ji : inj J)
    (l : RelabelRequest w I z o J n t f) (r : RelabelRequest w I z o J n u g) :
    t = u ∧ f = g := by
  obtain ⟨d,h,π,dt,hd,ph,pf⟩ := l
  obtain ⟨d',h',ρ,du,hd',rh,rg⟩ := r
  obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ dt du
  cases ji _ _ _ hd hd'
  cases graphValUnique H ph.1.1 rh.1.1 (fun i j => (ph.2 i j).trans (rh.2 i j).symm)
  exact ⟨rfl,graphValUnique H pf.1 rg.1 (fun i j => (pf.2 i j).trans (rg.2 i j).symm)⟩


end IU4102.Native
