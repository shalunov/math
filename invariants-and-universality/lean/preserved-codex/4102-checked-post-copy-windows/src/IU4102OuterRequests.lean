import IU4102AllHeightIncidence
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



/-- The fresh class is confined to this endpoint when a singleton
row supports extra copies above it. -/
def LocalMember (p q m : V) : Prop := ∃ b, val p m b ∧ ¬ Incident q b

def localMemberF (p q m : Nat) : F :=
  ex (both (valF (p+1) (m+1) 0) (.imp (incidentF (q+1) 0) .bot))

theorem localMemberS (s : Nat → V) (p q m : Nat) :
    sat (localMemberF p q m) s ↔ LocalMember (s p) (s q) (s m) := by
  simp only [localMemberF,LocalMember,exS,andS,Not,sat,incidentS,valS,push]

def FreeMembers (w a L W i j D p q : V) : Prop :=
  ∀ s b d h g, s ∈ w → b ∈ w → d ∈ w → maps h d w → maps g d w →
    ∃ m, m ∈ w ∧ m ∉ b ∧ Siblings w a L W i s m ∧ LocalMember p q m ∧
      ReadsDown D i m d h ∧ (j ∈ a → ReadsUp D j m d g)

def OuterTrials (w a L W i j D p : V) : Prop :=
  ∀ s b d h g, s ∈ w → b ∈ w → d ∈ w → maps h d w → maps g d w →
    ∃ m r, m ∈ w ∧ m ∉ b ∧ Siblings w a L W i s m ∧ val p m r ∧ r ∉ b ∧
      ReadsDown D i m d h ∧ (j ∈ a → ReadsUp D j m d g)

theorem PairSide.localAbundance (H : ZF V) (ad : AD w) (trees : AddressTrees w a L W)
    (side : PairSide w a L W k i j c p q e priv₀ local₀) (loc : local₀) (sw : s ∈ w) :
    emb (el w) (fun m => m ∈ w ∧ Siblings w a L W i s m ∧ LocalMember p q m) := by
  obtain ⟨r,rp⟩ := side.classes.representatives H ad trees
  obtain ⟨f,gf,fi⟩ := side.sharedClasses.other loc s sw
  obtain ⟨t,gt,read⟩ := chain H (graphWiden gf (D := el w) (fun _ h' => h'.1.1)) rp.1.1
  refine ⟨t,retype gt ?_,?_⟩
  · intro u m um
    obtain ⟨b,ub,bm⟩ := (read u m).mp um
    obtain ⟨⟨_,sb⟩,free⟩ := (typed gf ub).2
    exact ⟨(typed gt um).2,sb.trans (rp.1.2.2 b m bm),b,rp.2 b m bm,free⟩
  intro u v m um vm
  obtain ⟨b,ub,bm⟩ := (read u m).mp um
  obtain ⟨d,vd,dm⟩ := (read v m).mp vm
  cases rp.1.2.1 b d m bm dm
  exact fi u v b ub vd

theorem PairSide.localTests (H : ZF V) (ad : AD w) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ki : succ k i) (ij : succ i j) (ia : i ∈ a)
    (side : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀) :
    ∃ T, RealTests w T ∧ ∀ x D Y, val p x D → Passes w T x → RawAfter a D Y k →
      local₀ → FreeMembers w a L W i j Y p₂ q₂ := by
  have hw := trees.nats
  obtain ⟨T,gt,run⟩ := rosterTests H hw ad num bank chart ki ij ia
    (fun s m => Siblings w a L W i s m ∧ LocalMember p₂ q₂ m)
    (both (siblingsF 3 4 5 6 7 2 0) (localMemberF 8 9 0))
    (push a (push L (push W (push i (push p₂ fun _ => q₂)))))
    (by intros; simp only [andS,siblingsS,localMemberS,push])
  have oi := ordMember trees.height ia
  have ik : i ∉ k := fun ik => noSelfMem H i (oi.1 k (succMem ki) i ik)
  have jk : j ∉ k := fun jk => noSelfMem H i
    (oi.1 j (oi.1 k (succMem ki) j jk) i (succMem ij))
  refine ⟨T,gt,?_⟩
  intro x D Y xd pass post loc s b d h g sw bw dw gh gg
  obtain ⟨m,mw,⟨sm,free⟩,mb,down,up⟩ := (run x D xd pass).after post ia ik jk s sw
    (side.localAbundance H ad trees loc sw) b d h g bw dw gh gg
  exact ⟨m,mw,mb,sm,free,down,up⟩

end IU4102.Native
