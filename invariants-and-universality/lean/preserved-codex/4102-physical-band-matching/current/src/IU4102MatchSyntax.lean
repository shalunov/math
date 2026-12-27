import IU4102MatchReplace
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


def PatchIndex (w I z o J l n b h g : V) : Prop :=
  RequestCode I z o J l n b b h g ∧ n ∈ w ∧ b ∈ w ∧ MatchHistory w b h ∧ MatchHistory w b g

def PatchDemand (w I z o J u v D l r : V) : Prop :=
  ∀ n b h g, PatchIndex w I z o J l n b h g → ∃ t, PatchPair w u v b h g r t ∧ row D n t

def PatchRow (w I z o J u v D l T : V) : Prop :=
  ∀ r, r ∈ T ↔ maps r w w ∧ PatchDemand w I z o J u v D l r

def matchHistoryF (w b h : Nat) : F :=
  ex (both (mapsF 0 (w+1) (w+1)) (internalSameWordF (h+1) 0 (b+1)))

theorem matchHistoryS (ρ : Nat → V) (w b h : Nat) :
    sat (matchHistoryF w b h) ρ ↔ MatchHistory (ρ w) (ρ b) (ρ h) := by
  simp only [matchHistoryF,MatchHistory,exS,andS,mapsS,internalSameWordS,push]

def patchIndexF (w I z o J l n b h g : Nat) : F :=
  both (requestCodeF I z o J l n b b h g) (both (.mem n w) (both (.mem b w)
    (both (matchHistoryF w b h) (matchHistoryF w b g))))

theorem patchIndexS (ρ : Nat → V) (w I z o J l n b h g : Nat) :
    sat (patchIndexF w I z o J l n b h g) ρ ↔
      PatchIndex (ρ w) (ρ I) (ρ z) (ρ o) (ρ J) (ρ l) (ρ n) (ρ b) (ρ h) (ρ g) := by
  simp only [patchIndexF,PatchIndex,requestCodeS,andS,sat,matchHistoryS]

def patchPairF (w u v b h g r t : Nat) : F :=
  ex (ex (ex (ex (both (valF (u+4) (r+4) 3) (both (valF (v+4) (r+4) 2)
    (both (valF (u+4) (t+4) 1) (both (valF (v+4) (t+4) 0)
      (both (fixedHeadF (w+4) (h+4) (b+4) 3 1) (fixedHeadF (w+4) (g+4) (b+4) 2 0)))))))))

theorem patchPairS (ρ : Nat → V) (w u v b h g r t : Nat) :
    sat (patchPairF w u v b h g r t) ρ ↔
      PatchPair (ρ w) (ρ u) (ρ v) (ρ b) (ρ h) (ρ g) (ρ r) (ρ t) := by
  simp only [patchPairF,PatchPair,exS,andS,valS,fixedHeadS,push]

def patchDemandF (w I z o J u v D l r : Nat) : F :=
  .all (.all (.all (.all (.imp (patchIndexF (w+4) (I+4) (z+4) (o+4) (J+4) (l+4) 3 2 1 0)
    (ex (both (patchPairF (w+5) (u+5) (v+5) 3 2 1 (r+5) 0) (rowF (D+5) 4 0)))))))

theorem patchDemandS (ρ : Nat → V) (w I z o J u v D l r : Nat) :
    sat (patchDemandF w I z o J u v D l r) ρ ↔
      PatchDemand (ρ w) (ρ I) (ρ z) (ρ o) (ρ J) (ρ u) (ρ v) (ρ D) (ρ l) (ρ r) := by
  simp only [patchDemandF,PatchDemand,sat,patchIndexS,exS,andS,patchPairS,rowS,push]

def patchRowF (w I z o J u v D l T : Nat) : F :=
  .all (iffF (.mem 0 (T+1)) (both (mapsF 0 (w+1) (w+1))
    (patchDemandF (w+1) (I+1) (z+1) (o+1) (J+1) (u+1) (v+1) (D+1) (l+1) 0)))

theorem patchRowS (ρ : Nat → V) (w I z o J u v D l T : Nat) :
    sat (patchRowF w I z o J u v D l T) ρ ↔
      PatchRow (ρ w) (ρ I) (ρ z) (ρ o) (ρ J) (ρ u) (ρ v) (ρ D) (ρ l) (ρ T) := by
  simp only [patchRowF,PatchRow,sat,iffS,andS,mapsS,patchDemandS,push]


end IU4102.Native
