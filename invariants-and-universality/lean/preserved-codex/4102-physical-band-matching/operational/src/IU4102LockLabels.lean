import IU4102LockLift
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



theorem SharedLabels.pull (H : ZF V) (trees : AddressTrees w a L W)
    (zk : void k) (ka : k ∈ a) (sh : SharedLabels w a L W k c True)
    (per : TreeAction w a L W U) :
    ∃ c', SharedLabels w a L W k c' True ∧
      ∀ x y, rel U k x y → (Incident c' x ↔ Incident c y) := by
  obtain ⟨R,act,inv⟩ := per.inverse H
  obtain ⟨h,kh⟩ := total act.family ka
  have perm := (typed act.family kh).2
  have back (m n : V) : val h m n ↔ rel U k n m := by
    rw [← inv]
    exact ⟨fun mn => ⟨h,kh,mn⟩,fun ⟨t,kt,mt⟩ => (unique act.family kt kh) ▸ mt⟩
  obtain ⟨c',lab,read⟩ := payloadCompose H sh.labels perm.1
  have inc (x y : V) (xy : rel U k x y) : Incident c' x ↔ Incident c y := by
    constructor
    · rintro ⟨r,rx⟩
      obtain ⟨v,rv,vx⟩ := (read _ _).mp rx
      exact ⟨r,(per.single ((back _ _).mp vx) xy) ▸ rv⟩
    rintro ⟨r,ry⟩
    exact ⟨r,(read _ _).mpr ⟨y,ry,(back _ _).mpr xy⟩⟩
  have sib (x y : V) : Siblings w a L W k x y := fun j m =>
    iff_of_false (fun p' => zk _ (trees.parentType p').1) (fun p' => zk _ (trees.parentType p').1)
  refine ⟨c',⟨lab,?_,fun x y _ => sib x y,?_,fun h' => (h' trivial).elim,?_⟩,inc⟩
  · intro x y z xz yz
    obtain ⟨l,xl,lz⟩ := (read _ _).mp xz
    obtain ⟨m,ym,mz⟩ := (read _ _).mp yz
    cases perm.2.1 _ _ _ lz mz
    exact sh.single _ _ _ xl ym
  · intro x _
    refine ⟨c',⟨?_,lab.2⟩,?_⟩
    · intro t tc
      obtain ⟨r,y,rw,yw,pr⟩ := lab.1 t tc
      exact ⟨r,y,rw,⟨⟨yw,sib _ _⟩,r,t,tc,pr⟩,pr⟩
    intro r s t rt st
    obtain ⟨l,rl,lt⟩ := (read _ _).mp rt
    obtain ⟨m,sm,mt⟩ := (read _ _).mp st
    cases perm.2.1 _ _ _ lt mt
    exact sh.single _ _ _ rl sm
  intro _ x xw
  obtain ⟨g,gg,gin⟩ := sh.other trivial x xw
  have gw : maps g w w := by
    refine ⟨?_,gg.2⟩
    intro t tg
    obtain ⟨r,y,rw,good,p'⟩ := gg.1 _ tg
    exact ⟨r,y,rw,good.1.1,p'⟩
  obtain ⟨f,gf,get⟩ := payloadCompose H gw perm.1
  refine ⟨f,⟨?_,gf.2⟩,?_⟩
  · intro t tf
    obtain ⟨r,y,rw,yw,p'⟩ := gf.1 _ tf
    obtain ⟨z,rz,zy⟩ := (get r y).mp ⟨t,tf,p'⟩
    exact ⟨r,y,rw,⟨⟨yw,sib _ _⟩,fun h' =>
      (typed gg rz).2.2 ((inc _ _ ((back _ _).mp zy)).mp h')⟩,p'⟩
  intro r s t rt st
  obtain ⟨l,rl,lt⟩ := (get _ _).mp rt
  obtain ⟨m,sm,mt⟩ := (get _ _).mp st
  cases perm.2.1 _ _ _ lt mt
  exact gin _ _ _ rl sm


end IU4102.Native
