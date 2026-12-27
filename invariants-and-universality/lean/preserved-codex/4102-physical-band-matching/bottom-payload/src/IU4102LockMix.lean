import IU4102LockAction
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



def StripMix (w I z o N k b u v h₀ h₁ r t : V) : Prop :=
  ∃ l m x y, val u r l ∧ val v r m ∧ val u t x ∧ val v t y ∧
    StripColumn w I z o N k b u v h₀ l x ∧ StripColumn w I z o N k b u v h₁ m y

def stripMixF (w I z o N k b u v h₀ h₁ r t : Nat) : F :=
  ex (ex (ex (ex (both (valF (u+4) (r+4) 3)
      (both (valF (v+4) (r+4) 2)
      (both (valF (u+4) (t+4) 1)
      (both (valF (v+4) (t+4) 0)
      (both (stripColumnF (w+4) (I+4) (z+4) (o+4) (N+4) (k+4) (b+4) (u+4) (v+4) (h₀+4) 3 1)
      (stripColumnF (w+4) (I+4) (z+4) (o+4) (N+4) (k+4) (b+4) (u+4) (v+4) (h₁+4) 2 0)))))))))

theorem stripMixS (ρ : Nat → V) (w I z o N k b u v h₀ h₁ r t : Nat) :
    sat (stripMixF w I z o N k b u v h₀ h₁ r t) ρ ↔
      StripMix (ρ w) (ρ I) (ρ z) (ρ o) (ρ N) (ρ k) (ρ b) (ρ u) (ρ v) (ρ h₀) (ρ h₁) (ρ r) (ρ t) := by
  simp only [stripMixF,StripMix,exS,andS,valS,stripColumnS,push]

theorem FitStrip.couple (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ki : succ k i) (ia : i ∈ a) (zk : void k) (prod : StreamProduct w u v)
    (left : FitStrip w a L W k b h₀) (right' : FitStrip w a L W k b h₁) :
    ∃ f, OpenParam w f ∧ ∀ r t, val f r t ↔ StripMix w I z o N k b u v h₀ h₁ r t := by
  obtain ⟨f,gf,rf⟩ := left.operator H trees num bank ki ia zk prod
  obtain ⟨g,gg,rg⟩ := right'.operator H trees num bank ki ia zk prod
  obtain ⟨h,gh,step⟩ := prod.openCoupling H trees.nats prod gf gg
  refine ⟨h,gh,?_⟩
  intro r t
  constructor
  · intro rt
    obtain ⟨l,rl⟩ := total prod.fst (typed gh.fn rt).1
    obtain ⟨m,rm⟩ := total prod.snd (typed gh.fn rt).1
    obtain ⟨x,lx⟩ := total gf.fn (typed prod.fst rl).2
    obtain ⟨y,my'⟩ := total gg.fn (typed prod.snd rm).2
    obtain ⟨d,dx,dy⟩ := prod.pair x y (typed gf.fn lx).2 (typed gg.fn my').2
    cases unique gh.fn rt (step r l m x y d rl rm lx my' dx dy)
    exact ⟨l,m,x,y,rl,rm,dx,dy,(rf _ _).mp lx,(rg _ _).mp my'⟩
  rintro ⟨l,m,x,y,rl,rm,tx,ty',lx,my'⟩
  exact step r l m x y t rl rm ((rf _ _).mpr lx) ((rg _ _).mpr my') tx ty'

def ReadyStrip (w a L W I z o J k l n b h₀ h₁ : V) : Prop :=
  RequestCode I z o J l n b b h₀ h₁ ∧ n ∈ w ∧ b ∈ w ∧
    FitStrip w a L W k b h₀ ∧ FitStrip w a L W k b h₁

def readyStripF (w a L W I z o J k l n b h₀ h₁ : Nat) : F :=
  both (requestCodeF I z o J l n b b h₀ h₁) (both (.mem n w) (both (.mem b w)
    (both (fitStripF w a L W k b h₀) (fitStripF w a L W k b h₁))))

theorem readyStripS (ρ : Nat → V) (w a L W I z o J k l n b h₀ h₁ : Nat) :
    sat (readyStripF w a L W I z o J k l n b h₀ h₁) ρ ↔
      ReadyStrip (ρ w) (ρ a) (ρ L) (ρ W) (ρ I) (ρ z) (ρ o) (ρ J) (ρ k) (ρ l)
        (ρ n) (ρ b) (ρ h₀) (ρ h₁) := by
  simp only [readyStripF,ReadyStrip,andS,requestCodeS,fitStripS,sat]


end IU4102.Native
