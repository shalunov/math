import IU4102ChangeIncidence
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



theorem MovedPath.under (lad : ladder w a L) (before : BankBelow U U' k)
    (mv : MovedPath w L W U k p q) : MovedPath w L W U' k p q := by
  have step {A B : V} (same : BankBelow A B k) (n y : V)
      (dig : MovedDigit w L W A k p n y) : MovedDigit w L W B k p n y := by
    obtain ⟨t,⟨r,m,l,e,loc,ml,re,tl⟩,ny⟩ := dig
    have rk : r ∈ k := by
      obtain ⟨_,_,⟨f,kf,nr⟩,_⟩ := loc
      rcases lad.2 k f kf with ⟨gf,_⟩|⟨gf,_⟩
      · exact (typed gf nr).2
      exact (typed gf nr).2
    exact ⟨t,⟨r,m,l,e,loc,(same r rk m l).mp ml,re,tl⟩,ny⟩
  refine ⟨mv.1,?_⟩
  intro n y
  rw [mv.2]
  exact and_congr_right fun _ => ⟨step before n y,step (fun i ik m l => (before i ik m l).symm) n y⟩

theorem TreeAction.prePath (H : ZF V) (trees : AddressTrees w a L W)
    (act : TreeAction w a L W U) (ka : k ∈ a) (lk : lim k) (gh : maps h w w) :
    ∃ u, maps u w w ∧ ∀ U', BankBelow U U' k → MovedPath w L W U' k u h := by
  obtain ⟨A,inv,rev⟩ := act.inverse H
  obtain ⟨u,gu,read⟩ := inv.movePath H trees ka lk gh
  have carried := (act.pathReverse H inv rev trees ka lk gu gh).mpr ((read u).mpr rfl)
  exact ⟨u,gu,fun _ before => carried.under trees.ladders before⟩

theorem samePathRequest (gh : maps h w w) (lk : lim k) (same : SameWord h v d) :
    PayloadRequest k d h v := by
  refine ⟨fun _ => same,?_⟩
  intro n t nd nt
  constructor
  · rintro (⟨_,x,nx,zx⟩|⟨h',_⟩)
    · exact unique gh ((same _ _ nd).mpr nx) nt ▸ zx
    exact (lk.2 h').elim
  exact fun zt => .inl ⟨.inr lk,t,(same _ _ nd).mp nt,zt⟩

theorem succBit (ki : succ k i) (v n : V) : ColumnZero i v n ↔ n ∈ v := by
  constructor
  · rintro (⟨zi|li,_⟩|⟨_,nv⟩)
    · exact (zi k (succMem ki)).elim
    · exact (li.2 ⟨k,ki⟩).elim
    exact nv
  exact fun nv => .inr ⟨⟨k,ki⟩,nv⟩

end IU4102.Native
