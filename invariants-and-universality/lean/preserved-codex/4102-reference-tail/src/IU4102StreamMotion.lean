import IU4102ReferenceTail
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


def RowMotion (U j x y : V) : Prop :=
  ∀ k l v, rel U j k l → (val x k v ↔ val y l v)

def rowMotionF (U j x y : Nat) : F :=
  .all (.all (.all (.imp (relF (U+3) (j+3) 2 1) (iffF (valF (x+3) 2 0) (valF (y+3) 1 0)))))

theorem rowMotionS (s : Nat → V) (U j x y : Nat) :
    sat (rowMotionF U j x y) s ↔
      RowMotion (s U) (s j) (s x) (s y) := by
  simp only [rowMotionF,RowMotion,sat,relS,iffS,valS,push]

def StreamMotion (w L W U i x y : V) : Prop :=
  maps y w w ∧ ((void i ∧ y = x) ∨ (∃ j, succ j i ∧ RowMotion U j x y) ∨
    (lim i ∧ MovedPath w L W U i x y))

def streamMotionF (w L W U i x y : Nat) : F :=
  both (mapsF y w w) (alt (both (voidF i) (.eq y x))
    (alt (ex (both (succF 0 (i+1)) (rowMotionF (U+1) 0 (x+1) (y+1))))
      (both (limF i) (movedPathF w L W U i x y))))

theorem streamMotionS (s : Nat → V) (w L W U i x y : Nat) :
    sat (streamMotionF w L W U i x y) s ↔
      StreamMotion (s w) (s L) (s W) (s U) (s i) (s x) (s y) := by
  simp only [streamMotionF,StreamMotion,andS,mapsS,orS,voidS,sat,exS,succS,rowMotionS,limS,movedPathS,push]

theorem TreeAction.streamMotion (H : ZF V) (per : TreeAction w a L W U) (trees : AddressTrees w a L W)
    (ia : i ∈ a) (gx : maps x w w) :
    ∃ y, maps y w w ∧ ∀ t, StreamMotion w L W U i x t ↔ t = y := by
  by_cases zi : void i
  · refine ⟨x,gx,fun t => ⟨?_,fun eq => eq.symm ▸
      (show StreamMotion w L W U i x x from ⟨gx,.inl ⟨zi,rfl⟩⟩)⟩⟩
    rintro ⟨_,⟨_,eq⟩|⟨j,ji,_⟩|⟨li,_⟩⟩
    · exact eq
    · exact (zi j (succMem ji)).elim
    exact (li.1 zi).elim
  by_cases si : ∃ j, succ j i
  · obtain ⟨j,ji⟩ := si
    have ja := trees.height.1 i ia j (succMem ji)
    obtain ⟨y,gy,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
      (fun l v => ∃ k, rel U j k l ∧ val x k v)
      (ex (both (relF 3 4 0 2) (valF 5 0 1))) (push U (push j fun _ => x))
      (by intros; simp only [exS,andS,relS,valS,push]) (by
        intro l lw
        obtain ⟨k,kl⟩ := per.ontoAt ja lw
        obtain ⟨v,kv⟩ := total gx (per.types kl).2.1
        refine ⟨v,(typed gx kv).2,fun t => ⟨?_,fun eq => ⟨k,kl,eq.symm ▸ kv⟩⟩⟩
        rintro ⟨b,bl,bt⟩
        exact unique gx ((per.distinct bl kl) ▸ bt) kv)
    have row' : RowMotion U j x y := by
      intro k l v kl
      refine ⟨fun kv => (read l v).mpr ⟨(per.types kl).2.2,k,kl,kv⟩,?_⟩
      intro lv
      obtain ⟨_,b,bl,bv⟩ := (read l v).mp lv
      exact (per.distinct bl kl) ▸ bv
    have spec : StreamMotion w L W U i x y := ⟨gy,.inr (.inl ⟨j,ji,row'⟩)⟩
    refine ⟨y,gy,fun t => ⟨?_,fun eq => eq.symm ▸ spec⟩⟩
    rintro ⟨gt,⟨h',_⟩|⟨b,bi,mv⟩|⟨li,_⟩⟩
    · exact (zi h').elim
    · have eq := predEq H bi ji
      subst b
      apply graphValUnique H gt gy
      intro l v
      by_cases lw : l ∈ w
      · obtain ⟨k,kl⟩ := per.ontoAt ja lw
        exact (mv k l v kl).symm.trans (row' k l v kl)
      exact iff_of_false (fun e' => lw (typed gt e').1) (fun e' => lw (typed gy e').1)
    exact (li.2 ⟨j,ji⟩).elim
  have li : lim i := ⟨zi,si⟩
  obtain ⟨y,gy,eq⟩ := per.movePath H trees ia li gx
  have spec : StreamMotion w L W U i x y := ⟨gy,.inr (.inr ⟨li,(eq y).mpr rfl⟩)⟩
  refine ⟨y,gy,fun t => ⟨?_,fun e' => e'.symm ▸ spec⟩⟩
  rintro ⟨_,⟨h',_⟩|⟨j,ji,_⟩|⟨_,path⟩⟩
  · exact (zi h').elim
  · exact (si ⟨j,ji⟩).elim
  exact (eq t).mp path

theorem StreamMotion.reverse (H : ZF V) (per : TreeAction w a L W U) (trees : AddressTrees w a L W)
    (inv : TreeAction w a L W U') (rev : ∀ i l k, rel U' i l k ↔ rel U i k l)
    (ia : i ∈ a) (gx : maps x w w) (mv : StreamMotion w L W U i x y) :
    StreamMotion w L W U' i y x := by
  rcases mv with ⟨gy,⟨zi,rfl⟩|⟨j,ji,row'⟩|⟨li,path⟩⟩
  · exact ⟨gx,.inl ⟨zi,rfl⟩⟩
  · exact ⟨gx,.inr (.inl ⟨j,ji,fun l k v lk => (row' k l v ((rev j l k).mp lk)).symm⟩)⟩
  exact ⟨gx,.inr (.inr ⟨li,(per.pathReverse H inv rev trees ia li gx gy).mp path⟩)⟩


end IU4102.Native
