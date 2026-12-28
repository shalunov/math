import IU4102NativeStripRoster
import IU4102NativeMotionStrip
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



def FixesBelow (U k : V) : Prop := ∀ j m n, j ∈ k → rel U j m n → m = n

theorem StreamMotion.eqWhenFixedBelow (H : ZF V) (trees : AddressTrees w a L W)
    (per : TreeAction w a L W U) (ka : k ∈ a) (gx : maps x w w)
    (fixed : FixesBelow U k) (mv : StreamMotion w L W U k x y) : y = x := by
  rcases mv with ⟨gy,⟨_,eq⟩|⟨j,jk,row'⟩|⟨lk,path⟩⟩
  · exact eq
  · apply graphValUnique H gy gx
    intro m v
    by_cases mw : m ∈ w
    · obtain ⟨n,mn⟩ := per.defined (trees.height.1 _ ka _ (succMem jk)) mw
      cases fixed j m n (succMem jk) mn
      exact (row' m m v mn).symm
    exact iff_of_false (fun h => mw (typed gy h).1) (fun h => mw (typed gx h).1)
  have identity : MovedPath w L W U k x x := by
    apply (per.pathExact H trees ka lk gx gx).mpr
    intro n j p q pn qn
    cases (physicalLocationUnique H trees.nats trees.ladders (trees.wordBank ka) pn qn).2
    obtain ⟨s,r,nj,⟨b,_,nb,_⟩,jr,rp⟩ := pn
    have jk := ladderRankBelow trees.ladders nj
    obtain ⟨q,pq⟩ := per.defined (trees.height.1 _ ka _ jk) (typed (trees.decode ka nj nb jr).1 rp).2
    exact fixed j p q jk pq ▸ pq
  obtain ⟨z,_,read⟩ := per.movePath H trees ka lk gx
  exact ((read y).mp path).trans ((read x).mp identity).symm

theorem LiftGraph.stripReadAtFixedLower (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (act : TreeAction w a L W U) (fix : FixesBelow U k) (send : SendsPrefix U k h)
    (lift' : LiftGraph w I z o N L W U g) (xr : val g x r)
    (lh : val h l m) (jl : CellPosition w I z o N j k l n)
    (dm : CellPosition w I z o N d k m n) (v : V) :
    val r j v ↔ val x d v := by
  obtain ⟨b,q,q',mb,src,step,read⟩ := lift'.motionStripRead H trees num bank act send xr lh jl
  have eq := step.eqWhenFixedBelow H trees act (jl.extent bank).2.1 src.1 fix
  subst q'
  exact (read v).trans ((src.2 n v).trans
    ((and_iff_right dm.1).trans (dm.digit H trees.nats num bank mb x v)))

theorem LiftGraph.spliceStripAtFixedLower (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (fix : FixesBelow U k) (mask : ∀ j, j ∈ M ↔ BottomStrip w I z o N k b j)
    (act : TreeAction w a L W U) (send : SendsPrefix U k h)
    (lift' : LiftGraph w I z o N L W U g) (xr : val g x r) (gh : maps h b w) :
    CopyStrip w I z o N k b h x y t ↔ FixedHead w r M y t := by
  constructor
  · intro cp
    refine ⟨cp.1,?_⟩
    intro j v
    by_cases jm : j ∈ M
    · obtain ⟨l,n,lb,jl⟩ := (mask j).mp jm
      obtain ⟨m,lm⟩ := total gh lb
      obtain ⟨d,dm⟩ := bank.position H trees.nats num (jl.extent bank).2.1 (typed gh lm).2 jl.1
      have eq := (cp.2.2 _ _ _ _ _ v lb lm jl dm).trans
        (lift'.stripReadAtFixedLower H trees num bank act fix send xr lm jl dm v).symm
      exact eq.trans ⟨fun rv => .inl ⟨jm,rv⟩,fun e' => (e'.resolve_right fun r' => r'.1 jm).2⟩
    exact (cp.2.1 j (fun h' => jm ((mask j).mpr h')) v).trans
      ⟨fun yv => .inr ⟨jm,yv⟩,fun e' => (e'.resolve_left fun r' => jm r'.1).2⟩
  intro join
  refine ⟨join.1,fun j ne => join.tail (fun h' => ne ((mask j).mp h')),?_⟩
  intro l m n j d v lb lm jl dm
  exact (join.head j v ((mask j).mpr ⟨l,n,lb,jl⟩)).symm.trans
    (lift'.stripReadAtFixedLower H trees num bank act fix send xr lm jl dm v)


#print axioms LiftGraph.spliceStripAtFixedLower
end IU4102.Native
