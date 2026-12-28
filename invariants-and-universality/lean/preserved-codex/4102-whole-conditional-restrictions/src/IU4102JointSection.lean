import IU4102MatchAllHeights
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

def Sectioned (w u v S h g D n r : V) : Prop :=
  ∃ t, PatchPair w u v S h g r t ∧ row D n t

def sectionedF (w u v S h g D n r : Nat) : F :=
  ex (both (patchPairF (w+1) (u+1) (v+1) (S+1) (h+1) (g+1) (r+1) 0)
    (rowF (D+1) (n+1) 0))

theorem sectionedS (ρ : Nat → V) (w u v S h g D n r : Nat) :
    sat (sectionedF w u v S h g D n r) ρ ↔
    Sectioned (ρ w) (ρ u) (ρ v) (ρ S) (ρ h) (ρ g) (ρ D) (ρ n) (ρ r) := by
  simp only [sectionedF,Sectioned,exS,andS,patchPairS,rowS,push]

theorem PatchPair.arbitrary (H : ZF V) (prod : StreamProduct w u v)
    (gh : maps h w w) (gg : maps g w w) (gr : maps r w w) (S : V) :
    ∃ t, PatchPair w u v S h g r t := by
  obtain ⟨x,rx⟩ := total prod.fst gr
  obtain ⟨y,ry⟩ := total prod.snd gr
  obtain ⟨l,gl,fl⟩ := fixedHead H gh S (typed prod.fst rx).2
  obtain ⟨m,gm,fm⟩ := fixedHead H gg S (typed prod.snd ry).2
  obtain ⟨t,tl,tm⟩ := prod.pair l m gl gm
  exact ⟨t,x,y,l,m,rx,ry,tl,tm,(fl l).mpr rfl,(fm m).mpr rfl⟩

theorem FixedHead.common (left : FixedHead w h S x l) (right' : FixedHead w h S y m)
    (k : V) (same : ∀ j, j ∈ k → j ∉ S → ∀ v, val x j v ↔ val y j v) :
    SameWord l m k := by
  intro j v jk
  by_cases js : j ∈ S
  · exact (left.head _ _ js).symm.trans (right'.head _ _ js)
  exact (left.tail js v).trans ((same _ jk js v).trans (right'.tail js v).symm)

theorem PatchPair.common (prod : StreamProduct w u v)
    (left : PatchPair w u v S h g r t) (right' : PatchPair w u v S h g s b)
    (kw : k ∈ w) (same : SameWord r s k) : SameWord t b k := by
  obtain ⟨x,y,l,m,rx,ry,tl,tm,fl,fm⟩ := left
  obtain ⟨x',y',l',m',sx,sy,bl,bm,fl',fm'⟩ := right'
  obtain ⟨a₀,a₁⟩ := (prod.prefixEq _ _ _ _ _ _ _ rx ry sx sy kw).mp same
  exact (prod.prefixEq _ _ _ _ _ _ _ tl tm bl bm kw).mpr
    ⟨fl.common fl' k (fun _ jk _ v => a₀ _ v jk),fm.common fm' k (fun _ jk _ v => a₁ _ v jk)⟩

theorem PatchPair.uniqueOutput (H : ZF V) (hw : omega w) (prod : StreamProduct w u v)
    (left : PatchPair w u v S h g r t) (right' : PatchPair w u v S h g r b) :
    t = b := by
  obtain ⟨x,y,l,m,rx,ry,tl,tm,fl,fm⟩ := left
  obtain ⟨x',y',l',m',sx,sy,bl,bm,fl',fm'⟩ := right'
  cases unique prod.fst rx sx
  cases unique prod.snd ry sy
  cases graphValUnique H fl.1 fl'.1 (fun j v => (fl.2 j v).trans (fl'.2 j v).symm)
  cases graphValUnique H fm.1 fm'.1 (fun j v => (fm.2 j v).trans (fm'.2 j v).symm)
  exact prod.uniquePair H hw tl tm bl bm

end IU4102.Native
