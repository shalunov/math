import IU4102WordRefine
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

def internalSameWordF (x y k : Nat) : F :=
  .all (.all (.imp (.mem 1 (k+2)) (iffF (valF (x+2) 1 0) (valF (y+2) 1 0))))

theorem internalSameWordS (s : Nat → V) (x y k : Nat) :
    sat (internalSameWordF x y k) s ↔
      SameWord (s x) (s y) (s k) := by
  simp only [internalSameWordF,SameWord,sat,iffS,valS,push]

def internalRealOpenF (w D : Nat) : F :=
  .all (.imp (.mem 0 (D+1)) (ex (both (.mem 0 (w+2)) (.all (.imp (mapsF 0 (w+3) (w+3))
    (.imp (internalSameWordF 2 0 1) (.mem 0 (D+3))))))))

theorem internalRealOpenS (s : Nat → V) (w D : Nat) :
    sat (internalRealOpenF w D) s ↔
      RealOpen (s w) (s D) := by
  simp only [internalRealOpenF,RealOpen,sat,exS,andS,mapsS,internalSameWordS,push]

def internalRealDenseF (w D : Nat) : F :=
  .all (.all (.imp (mapsF 1 (w+2) (w+2)) (.imp (.mem 0 (w+2))
    (ex (both (mapsF 0 (w+3) (w+3)) (both (internalSameWordF 2 0 1) (.mem 0 (D+3))))))))

theorem internalRealDenseS (s : Nat → V) (w D : Nat) :
    sat (internalRealDenseF w D) s ↔
      RealDense (s w) (s D) := by
  simp only [internalRealDenseF,RealDense,sat,exS,andS,mapsS,internalSameWordS,push]

def internalRealTestsF (w D : Nat) : F :=
  both (.all (.imp (.mem 0 (D+1)) (ex (ex (both (.mem 1 (w+3)) (both
    (both (.all (.imp (.mem 0 1) (mapsF 0 (w+4) (w+4))))
      (both (internalRealOpenF (w+3) 0) (internalRealDenseF (w+3) 0))) (pairF 2 1 0)))))))
    (.all (.imp (.mem 0 (w+1)) (totalF (D+1) 0)))

theorem internalRealTestsS (s : Nat → V) (w D : Nat) :
    sat (internalRealTestsF w D) s ↔
      RealTests (s w) (s D) := by
  simp only [internalRealTestsF,RealTests,graph,el,sat,exS,andS,mapsS,internalRealOpenS,internalRealDenseS,pairS,totalS,push]

def internalPassesF (w D x : Nat) : F :=
  .all (.imp (.mem 0 (w+1)) (rowF (D+1) 0 (x+1)))

theorem internalPassesS (s : Nat → V) (w D x : Nat) :
    sat (internalPassesF w D x) s ↔
      Passes (s w) (s D) (s x) := by
  simp only [internalPassesF,Passes,sat,rowS,push]

def ForcedBit (w F₀ t p q x k i : V) : Prop :=
  HoldsOn w x k (fun y => ChartBit F₀ t p q y i)

def forcedBitF (w F₀ t p q x k i : Nat) : F :=
  ex (both (internalRealTestsF (w+1) 0) (.all (.imp (mapsF 0 (w+2) (w+2))
    (.imp (internalSameWordF (x+2) 0 (k+2)) (.imp (internalPassesF (w+2) 1 0)
      (chartBitF (F₀+2) (t+2) (p+2) (q+2) 0 (i+2)))))))

theorem forcedBitS (s : Nat → V) (w F₀ t p q x k i : Nat) :
    sat (forcedBitF w F₀ t p q x k i) s ↔
      ForcedBit (s w) (s F₀) (s t) (s p) (s q) (s x) (s k) (s i) := by
  simp only [forcedBitF,ForcedBit,HoldsOn,exS,andS,internalRealTestsS,sat,mapsS,internalSameWordS,internalPassesS,chartBitS,push]

theorem forcedSet (H : ZF V) (w θ F₀ t p q x k : V) :
    ∃ U : V, ∀ i, i ∈ U ↔ i ∈ θ ∧ ForcedBit w F₀ t p q x k i :=
  sep H θ (ForcedBit w F₀ t p q x k) (forcedBitF 1 2 3 4 5 6 7 0)
    (push w (push F₀ (push t (push p (push q (push x (fun _ => k))))))) (by intro; simp only [forcedBitS,push])


end IU4102.Native
