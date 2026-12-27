import IU4102MatchRetraction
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

theorem bitDetermined (H : ZF V) (bp : Bits p) (bq : Bits q)
    (eq : void p ↔ void q) : p = q := by
  have vz {x y : V} (a : void x) (b : void y) : x = y :=
    ext H fun v => iff_of_false (a v) (b v)
  rcases bp with zp|⟨m,zm,mp⟩
  · exact vz zp (eq.mp zp)
  rcases bq with zq|⟨n,zn,nq⟩
  · exact vz (eq.mpr zq) zq
  cases vz zm zn
  exact succEq H mp nq

theorem baseVacancy (zk : void k) (gp : graph p (el w) Bits) (nv : val p n v) :
    ColumnZero k p n ↔ void v := by
  constructor
  · rintro (⟨_,b,nb,zb⟩|⟨⟨r,rk⟩,_⟩)
    · exact unique gp nb nv ▸ zb
    exact (zk r (succMem rk)).elim
  exact fun zv => .inl ⟨.inl zk,v,nv,zv⟩

theorem cellDetermined (H : ZF V) (p₀ : CellShape w k p) (q₀ : CellShape w k q)
    (read : ∀ n, n ∈ w → (ColumnZero k p n ↔ ColumnZero k q n) ∧
      (lim k → ∀ d, val p n d ↔ val q n d)) : p = q := by
  by_cases zk : void k
  · have gp := p₀.1 zk
    have gq := q₀.1 zk
    apply graphValUnique H gp gq
    intro n v
    by_cases nw : n ∈ w
    · obtain ⟨x,nx⟩ := total gp nw
      obtain ⟨y,ny⟩ := total gq nw
      have vac := (baseVacancy zk gp nx).symm.trans ((read n nw).1.trans (baseVacancy zk gq ny))
      cases bitDetermined H (typed gp nx).2 (typed gq ny).2 vac
      exact ⟨fun nv => unique gp nx nv ▸ ny,fun nv => unique gq ny nv ▸ nx⟩
    exact iff_of_false (fun nv => nw (typed gp nv).1) (fun nv => nw (typed gq nv).1)
  by_cases sk : ∃ j, succ j k
  · obtain ⟨j,jk⟩ := sk
    apply ext H
    intro n
    by_cases nw : n ∈ w
    · exact (succBit jk p n).symm.trans ((read n nw).1.trans (succBit jk q n))
    exact iff_of_false (fun np => nw (p₀.2.1 j jk _ np)) (fun nq => nw (q₀.2.1 j jk _ nq))
  have lk : lim k := ⟨zk,sk⟩
  have gp := p₀.2.2 lk
  have gq := q₀.2.2 lk
  apply graphValUnique H gp gq
  intro n v
  by_cases nw : n ∈ w
  · exact (read n nw).2 lk v
  exact iff_of_false (fun nv => nw (typed gp nv).1) (fun nv => nw (typed gq nv).1)


end IU4102.Native
