import IU4102JointTests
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

theorem FixedHead.replaceInput (gx : maps x w w) (gy : maps y w w)
    (fix : FixedHead w h S x t) (agree : ∀ j, j ∈ w → j ∉ S → ∀ i, val x j i ↔ val y j i) :
    FixedHead w h S y t := by
  refine ⟨fix.1,?_⟩
  intro j i
  rw [fix.2]
  exact or_congr Iff.rfl
    ⟨fun p => ⟨p.1,(agree _ (typed gx p.2).1 p.1 _).mp p.2⟩,
      fun p => ⟨p.1,(agree _ (typed gy p.2).1 p.1 _).mpr p.2⟩⟩

theorem TailTest.change (prod : StreamProduct w u v)
    (test : TailTest w u v S h g D A)
    (nw : n ∈ w) (hit : row A n r) (rx : val u r x) (ry : val v r y)
    (sl : val u s l) (sm : val v s m)
    (fst : ∀ j, j ∈ w → j ∉ S → ∀ i, val x j i ↔ val l j i)
    (snd : ∀ j, j ∈ w → j ∉ S → ∀ i, val y j i ↔ val m j i) :
    row A n s := by
  obtain ⟨t,⟨x',y',a',b',rx',ry',ta,tb,fa,fb⟩,ok⟩ :=
    (test.read _ _ nw (typed prod.fst rx).1).mp hit
  cases unique prod.fst rx rx'
  cases unique prod.snd ry ry'
  exact (test.read _ _ nw (typed prod.fst sl).1).mpr
    ⟨t,⟨l,m,a',b',sl,sm,ta,tb,fa.replaceInput (typed prod.fst rx).2 (typed prod.fst sl).2 fst,
      fb.replaceInput (typed prod.snd ry).2 (typed prod.snd sm).2 snd⟩,ok⟩

theorem TailTest.serve (H : ZF V) (prod : StreamProduct w u v)
    (test : TailTest w u v S h g D A) (nw : n ∈ w)
    (hit : Served w A n r c) (gr : maps r w w) (gs : maps s w w)
    (agree : Locks u v B r s) (bd : ∀ j, j ∈ c → j ∉ S → j ∈ B) :
    Served w A n s c := by
  refine ⟨hit.1,?_⟩
  intro t gt st
  obtain ⟨x,rx⟩ := total prod.fst gr
  obtain ⟨y,ry⟩ := total prod.snd gr
  obtain ⟨l,sl⟩ := total prod.fst gs
  obtain ⟨m,sm⟩ := total prod.snd gs
  obtain ⟨p,tp⟩ := total prod.fst gt
  obtain ⟨q,tq⟩ := total prod.snd gt
  obtain ⟨xl,ym⟩ := agree _ _ _ _ rx ry sl sm
  obtain ⟨lp,mq⟩ := (prod.prefixEq _ _ _ _ _ _ _ sl sm tp tq hit.1).mp st
  obtain ⟨a',ga,xa⟩ := fixedHead H (typed prod.fst rx).2 c (typed prod.fst tp).2
  obtain ⟨b',gb,yb⟩ := fixedHead H (typed prod.snd ry).2 c (typed prod.snd tq).2
  obtain ⟨r',ra,rb⟩ := prod.pair _ _ ga gb
  have fa := (xa _).mpr rfl
  have fb := (yb _).mpr rfl
  have eq := (prod.prefixEq _ _ _ _ _ _ _ rx ry ra rb hit.1).mpr ⟨fa.head,fb.head⟩
  apply test.change prod nw (hit.2 _ (typed prod.fst ra).1 eq) ra rb tp tq
  · intro j _ js i
    by_cases jc : j ∈ c
    · exact (fa.head _ _ jc).symm.trans ((xl _ _ (bd _ jc js)).trans (lp _ _ jc))
    exact fa.tail jc i
  intro j _ js i
  by_cases jc : j ∈ c
  · exact (fb.head _ _ jc).symm.trans ((ym _ _ (bd _ jc js)).trans (mq _ _ jc))
  exact fb.tail jc i

end IU4102.Native
