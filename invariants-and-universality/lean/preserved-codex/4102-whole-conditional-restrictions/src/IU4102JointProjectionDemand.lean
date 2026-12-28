import IU4102JointFullTests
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

def Accessible (w p h x : V) : Prop :=
  ∀ l, l ∈ w → ∃ s y, val p s y ∧ sub h s ∧ SameWord x y l

def InFibreHit (p D i h x : V) : Prop :=
  ∃ s, val p s x ∧ sub h s ∧ row D i s

def accessibleF (w p h x : Nat) : F :=
  .all (.imp (.mem 0 (w+1)) (ex (ex (both (valF (p+3) 1 0)
    (both (subF (h+3) 1) (internalSameWordF (x+3) 0 2))))))

def inFibreHitF (p D i h x : Nat) : F :=
  ex (both (valF (p+1) 0 (x+1)) (both (subF (h+1) 0) (rowF (D+1) (i+1) 0)))

def FibreRequest (w I z o J p D n x : V) : Prop :=
  maps x w w ∧ ∀ i h, FiberIndex w I z o J n i h → Accessible w p h x → InFibreHit p D i h x

def fibreRequestF (w I z o J p D n x : Nat) : F :=
  both (mapsF x w w) (.all (.all
    (.imp (fiberIndexF (w+2) (I+2) (z+2) (o+2) (J+2) (n+2) 1 0)
      (.imp (accessibleF (w+2) (p+2) 0 (x+2))
        (inFibreHitF (p+2) (D+2) 1 0 (x+2))))))

theorem fibreRequestS (ρ : Nat → V) (w I z o J p D n x : Nat) :
    sat (fibreRequestF w I z o J p D n x) ρ ↔
      FibreRequest (ρ w) (ρ I) (ρ z) (ρ o) (ρ J) (ρ p) (ρ D) (ρ n) (ρ x) := by
  simp only [fibreRequestF,FibreRequest,accessibleF,Accessible,inFibreHitF,InFibreHit,sat,
    andS,exS,mapsS,fiberIndexS,valS,subS,internalSameWordS,rowS,push]

theorem OpenParam.relativeOpen (H : ZF V) (hw : omega w)
    (op : OpenParam w p) (tests : RealTests w D) (hy : past y k h) (kw : k ∈ w)
    (good : Accessible w p h x → InFibreHit p D i h x) :
    ∃ l, l ∈ w ∧ ∀ t, maps t w w → SameWord x t l → Accessible w p h t →
      InFibreHit p D i h t := by
  by_cases yes : Accessible w p h x
  · obtain ⟨r,rx,sub',A,iA,ra⟩ := good yes
    obtain ⟨l,lw,stay⟩ := (typed tests iA).2.2.1 r ra
    obtain ⟨d,dw,ld,kd⟩ := jointLength H hw lw kw
    obtain ⟨b,bw,get⟩ := op.openMap _ _ _ rx dw
    refine ⟨b,bw,?_⟩
    intro t gt same _
    obtain ⟨s,st,rs⟩ := get t gt same
    exact ⟨s,st,subStep H hy sub' (rs.cut kd),A,iA,stay _ (typed op.fn st).1 (rs.cut ld)⟩
  have miss : ∃ l, l ∈ w ∧ ¬ ∃ s y, val p s y ∧ sub h s ∧ SameWord x y l :=
    Classical.byContradiction fun bad => yes fun l lw =>
      Classical.byContradiction fun no => bad ⟨l,lw,no⟩
  obtain ⟨l,lw,no⟩ := miss
  refine ⟨l,lw,?_⟩
  intro t _ xt acc
  obtain ⟨s,y,sy,hs,ty⟩ := acc l lw
  exact (no ⟨s,y,sy,hs,xt.trans ty⟩).elim

end IU4102.Native
