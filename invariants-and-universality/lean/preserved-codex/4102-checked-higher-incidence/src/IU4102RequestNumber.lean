import IU4102IncidentPatch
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



def Available (w Z s : V) : Prop :=
  ∀ b, b ∈ w → ∃ m, m ∈ w ∧ row Z s m ∧ m ∉ b

def availableF (w Z s : Nat) : F :=
  .all (.imp (.mem 0 (w+1)) (ex (both (.mem 0 (w+2))
    (both (rowF (Z+2) (s+2) 0) (.imp (.mem 0 1) .bot)))))

theorem availableS (env : Nat → V) (w Z s : Nat) :
    sat (availableF w Z s) env ↔
      Available (env w) (env Z) (env s) := by
  simp only [availableF,Available,sat,exS,andS,rowS,Not,push]

theorem availableOfEmb (H : ZF V) (hw : omega w)
    (ab : emb (el w) (fun m => m ∈ w ∧ row Z s m)) : Available w Z s := by
  obtain ⟨f,gf,fi⟩ := ab
  have gw : maps f w w := graphWiden gf (fun _ m => m.1)
  intro b bw
  obtain ⟨d,dw,bd⟩ := reverseBound H hw gw fi bw
  obtain ⟨m,dm⟩ := total gf dw
  have t := (typed gf dm).2
  exact ⟨m,t.1,t.2,fun mb => noSelfMem H d (bd d m dm mb)⟩

def RequestCode (I z o J l s b d h g : V) : Prop :=
  ∃ r t u v y, PairNumber I z o l s r ∧ PairNumber I z o r b t ∧
    PairNumber I z o t d u ∧ PairNumber I z o u v y ∧ val J h v ∧ val J g y

def requestCodeF (I z o J l s b d h g : Nat) : F :=
  ex (ex (ex (ex (ex (both (rosterNumberF (I+5) (z+5) (o+5) (l+5) (s+5) 4)
    (both (rosterNumberF (I+5) (z+5) (o+5) 4 (b+5) 3) (both (rosterNumberF (I+5) (z+5) (o+5) 3 (d+5) 2)
      (both (rosterNumberF (I+5) (z+5) (o+5) 2 1 0) (both (valF (J+5) (h+5) 1)
        (valF (J+5) (g+5) 0))))))))))

theorem requestCodeS (env : Nat → V) (I z o J l s b d h g : Nat) :
    sat (requestCodeF I z o J l s b d h g) env ↔
      RequestCode (env I) (env z) (env o) (env J) (env l) (env s) (env b) (env d) (env h) (env g) := by
  simp only [requestCodeF,RequestCode,exS,andS,rosterNumberS,valS,push]

theorem PairNumbering.request (num : PairNumbering w I z o)
    (index : graph J (history w) (el w))
    (sw : s ∈ w) (bw : b ∈ w) (dw : d ∈ w) (gh : maps h d w) (gg : maps g d w) :
    ∃ l, l ∈ w ∧ RequestCode I z o J l s b d h g := by
  obtain ⟨v,hv⟩ := total index ⟨d,dw,gh⟩
  obtain ⟨y,gy⟩ := total index ⟨d,dw,gg⟩
  obtain ⟨u,uw,uy⟩ := num.encode v y (typed index hv).2 (typed index gy).2
  obtain ⟨t,tw,td⟩ := num.encode d u dw uw
  obtain ⟨r,rw,rb⟩ := num.encode b t bw tw
  obtain ⟨l,lw,ls⟩ := num.encode s r sw rw
  exact ⟨l,lw,r,t,u,v,y,ls,rb,td,uy,hv,gy⟩

theorem RequestCode.unique (num : PairNumbering w I z o) (ij : inj J)
    (left : RequestCode I z o J l s b d h g) (right' : RequestCode I z o J l s' b₁ d₁ h₁ g₁) :
    s = s' ∧ b = b₁ ∧ d = d₁ ∧ h = h₁ ∧ g = g₁ := by
  obtain ⟨_,_,_,_,_,ls,rb,td,uy,hv,gy⟩ := left
  obtain ⟨_,_,_,_,_,ls',rb',td',uy',hv',gy'⟩ := right'
  obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ ls ls'
  obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ rb rb'
  obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ td td'
  obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ uy uy'
  exact ⟨rfl,rfl,rfl,ij _ _ _ hv hv',ij _ _ _ gy gy'⟩

end IU4102.Native
