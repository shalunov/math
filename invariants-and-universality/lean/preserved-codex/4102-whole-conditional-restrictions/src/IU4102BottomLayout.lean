import IU4102OriginalTests
import IU4102LockEdges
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

/-- Each distinct bottom slot has one address, including slots
identified across a split at zero. -/
structure BottomLayout (w k c₀ c₁ f g : V) : Prop where
  left : maps f w w
  right : maps g w w
  inj₀ : inj f
  inj₁ : inj g
  covers : ∀ l, l ∈ w → (∃ m, val f m l) ∨ (∃ n, val g n l)
  same : ∀ m n l, val f m l → val g n l → (void k → SharedIndex c₀ c₁ m n) ∧
    (¬ void k → m = n)
  common : ∀ m n l, val f m l → ((void k ∧ SharedIndex c₀ c₁ m n) ∨ (¬ void k ∧ m = n)) →
    val g n l

/-- Above zero both sides use the same slot numbers. At zero, the left
slots occupy the range of the right shared labels. Each private right
slot keeps its own number outside that range. -/
theorem bottomLayout (H : ZF V) (left : SharedLabels w a L W k c₀ priv₀)
    (right : SharedLabels w a L W k c₁ priv₁) :
    ∃ f g, BottomLayout w k c₀ c₁ f g := by
  by_cases hk : ¬ void k
  · obtain ⟨f,gf,read⟩ := idGraph (A := el w) (B := el w) H ⟨w,fun _ => Iff.rfl⟩
      (fun _ h => h)
    have fi : inj f := fun m n l ml nl =>
      ((read m l).mp ml).2.symm.trans ((read n l).mp nl).2
    refine ⟨f,f,gf,gf,fi,fi,fun l lw => .inl ⟨l,(read l l).mpr ⟨lw,rfl⟩⟩,
      fun m n l ml nl => ⟨fun h => (hk h).elim,fun _ => fi m n l ml nl⟩,?_⟩
    rintro m n l ml (⟨h,_⟩|⟨_,rfl⟩)
    · exact (hk h).elim
    exact ml
  have zero : void k := Classical.byContradiction hk
  obtain ⟨g,gg,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (fun n l => (∃ m, SharedIndex c₀ c₁ m n ∧ val c₁ m l) ∨
      ((¬ ∃ r, val c₁ r n) ∧ l = n))
    (alt (ex (both (sharedIndexF 3 4 0 2) (valF 4 0 1)))
      (both (.imp (ex (valF 4 0 2)) .bot) (.eq 0 1))) (push c₀ fun _ => c₁)
    (by intros; simp only [orS,exS,andS,sharedIndexS,valS,sat,Not,push]) (by
      intro n nw
      by_cases share : ∃ r, val c₁ r n
      · obtain ⟨r,rn⟩ := share
        obtain ⟨m,rm⟩ := total left.labels (typed right.labels rn).1
        obtain ⟨l,ml⟩ := total right.labels (typed left.labels rm).2
        refine ⟨l,(typed right.labels ml).2,fun b =>
          ⟨?_,fun eq => .inl ⟨m,⟨r,rm,rn⟩,eq.symm ▸ ml⟩⟩⟩
        rintro (⟨d,⟨s,sd,sn⟩,db⟩|⟨no,_⟩)
        · cases right.single r s n rn sn
          cases unique left.labels rm sd
          exact unique right.labels db ml
        exact (no ⟨r,rn⟩).elim
      refine ⟨n,nw,fun b => ⟨?_,fun eq => .inr ⟨share,eq⟩⟩⟩
      rintro (⟨_,⟨r,_,rn⟩,_⟩|⟨_,eq⟩)
      · exact (share ⟨r,rn⟩).elim
      exact eq)
  have common (m n l : V) (ml : val c₁ m l) (nl : val g n l) : SharedIndex c₀ c₁ m n := by
    rcases ((read n l).mp nl).2 with ⟨d,sh,dl⟩|⟨no,rfl⟩
    · exact right.single d m l dl ml ▸ sh
    exact (no ⟨m,ml⟩).elim
  refine ⟨c₁,g,right.labels,gg,right.single,?_,?_,
    fun m n l ml nl => ⟨fun _ => common m n l ml nl,fun h => (h zero).elim⟩,?_⟩
  · intro n n' l nl nl'
    by_cases share : ∃ m, val c₁ m l
    · obtain ⟨m,ml⟩ := share
      obtain ⟨r,rm,rn⟩ := common m n l ml nl
      obtain ⟨s,sm,sn⟩ := common m n' l ml nl'
      cases left.single r s m rm sm
      exact unique right.labels rn sn
    have fixed (b : V) (bl : val g b l) : l = b :=
      (((read b l).mp bl).2.resolve_left fun ⟨m,_,ml⟩ => share ⟨m,ml⟩).2
    exact (fixed n nl).symm.trans (fixed n' nl')
  · intro l lw
    by_cases share : ∃ m, val c₁ m l
    · exact .inl share
    exact .inr ⟨l,(read l l).mpr ⟨lw,.inr ⟨share,rfl⟩⟩⟩
  rintro m n l ml (⟨_,r,rm,rn⟩|⟨h,_⟩)
  · exact (read n l).mpr ⟨(typed right.labels rn).2,.inl ⟨m,⟨r,rm,rn⟩,ml⟩⟩
  exact (h zero).elim

#print axioms bottomLayout
end IU4102.Native

