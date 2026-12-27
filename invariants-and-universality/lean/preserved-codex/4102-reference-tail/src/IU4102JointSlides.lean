import IU4102SlidingWindows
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


theorem DiagramMove.rankTransfer (act : DiagramMove w a L W U D T)
    (src : ∀ f, val D i f ↔ val D₀ i f) (tgt : ∀ f, val T i f ↔ val T₀ i f) (g : V) :
    val T₀ i g ↔ i ∈ a ∧ MovedRank w L W U D₀ i g := by
  refine (tgt g).symm.trans ((act.acts.2 i g).trans (and_congr Iff.rfl ?_))
  exact ⟨fun ⟨f,df,mv⟩ => ⟨f,(src f).mp df,mv⟩,fun ⟨f,df,mv⟩ => ⟨f,(src f).mpr df,mv⟩⟩

theorem DiagramMove.splice (head : DiagramMove w a L W U D T)
    (tail' : DiagramMove w a L W U D' T₁)
    (rd : RawAddressData w a D₀) (rt : RawAddressData w a T₀)
    (hd : RawBelow D D₀ k) (ht : RawBelow T T₀ k)
    (sd : RawAfter a D' D₀ k) (st : RawAfter a T₁ T₀ k) : DiagramMove w a L W U D₀ T₀ := by
  refine ⟨head.per,rd,rt,rt.family,?_⟩
  intro i g
  by_cases ik : i ∈ k
  · exact head.rankTransfer (hd i ik) (ht i ik) g
  by_cases ia : i ∈ a
  · exact tail'.rankTransfer (sd i ia ik) (st i ia ik) g
  exact iff_of_false (fun v' => ia (typed rt.family v').1) (fun v' => ia v'.1)

structure Coupled (w u v f h l : V) : Prop where
  op : OpenParam w l
  run : ∀ r s x y b c, val l r s → val u r x → val v r y → val f x b → val h y c →
    val u s b ∧ val v s c

theorem StreamProduct.couple (H : ZF V) (hw : omega w) (prod : StreamProduct w u v)
    (og : OpenParam w f) (oh : OpenParam w h) : ∃ l, Coupled w u v f h l := by
  obtain ⟨l,op,read⟩ := prod.openCoupling H hw prod og oh
  refine ⟨l,op,?_⟩
  intro r s x y b c rs rx ry xb yc
  obtain ⟨s',sb,sc⟩ := prod.pair b c (typed og.fn xb).2 (typed oh.fn yc).2
  exact (unique op.fn (read r x y b c s' rx ry xb yc sb sc) rs) ▸
    (show val u s' b ∧ val v s' c from ⟨sb,sc⟩)

theorem Coupled.inside (hw' : k ∈ w) (prod : StreamProduct w u v)
    (og : OpenParam w f) (oh : OpenParam w h) (cp : Coupled w u v f h l)
    (rx : val u r x) (ry : val v r y) (left : InsideWord f x k) (right : InsideWord h y k) :
    InsideWord l r k := by
  intro s t st
  obtain ⟨a,sa⟩ := total prod.fst (typed cp.op.fn st).1
  obtain ⟨b,sb⟩ := total prod.snd (typed cp.op.fn st).1
  obtain ⟨d,ad⟩ := total og.fn (typed prod.fst sa).2
  obtain ⟨e',be⟩ := total oh.fn (typed prod.snd sb).2
  obtain ⟨td,te⟩ := cp.run s t a b d e' st sa sb ad be
  exact (prod.prefixEq r t x y d e' k rx ry td te hw').mpr ⟨left a d ad,right b e' be⟩

theorem IndependentChart.evaluate (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S ↔ j ∈ w ∧ HeadMask w I z o N k j) (ka : sub k a)
    (pair' : IndependentChart w X p u v S g p₀ p₁)
    (rx : val u r x) (ry : val v r y) (xd : val p x D) (yt : val p y T) :
    val p₀ r D ∧ ∀ b, val p₁ r b → RawBelow D b k ∧ RawAfter a T b k := by
  refine ⟨(pair'.fst r D).mpr ⟨x,rx,xd⟩,?_⟩
  intro b rb
  obtain ⟨l,rl,lb⟩ := (pair'.snd r b).mp rb
  exact chart.splice H hw num bank mask ka xd yt lb ((pair'.splice.atPair rx ry).mp rl)

end IU4102.Native
