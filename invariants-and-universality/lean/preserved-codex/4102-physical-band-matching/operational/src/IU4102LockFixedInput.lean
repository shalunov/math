import IU4102LockRigid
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



theorem PhysicalChart.replaceHead (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ n, n ∈ M ↔ n ∈ w ∧ HeadMask w I z o N i n)
    (ia : i ∈ a) (xd : val p x D) (yx : Y ∈ X) (same : RawBelow D Y i) :
    ∃ l, val p l Y ∧ SameWord x l M := by
  obtain ⟨y,yy⟩ := chart.onto H trees.nats num bank _ yx
  obtain ⟨l,gl,get⟩ := fixedHead H (typed chart.fn xd).1 M (typed chart.fn yy).1
  obtain ⟨T,lt⟩ := total chart.fn gl
  have join := (get _).mpr rfl
  obtain ⟨below,after⟩ := chart.splice H trees.nats num bank mask (trees.height.1 _ ia) xd yy lt join
  have raw := (chart.space _).mp (typed chart.fn lt).2
  have ry := (chart.space _).mp yx
  have eq : Y = T := by
    apply graphValUnique H ry.family raw.family
    intro j h
    by_cases ji : j ∈ i
    · exact (same j ji h).symm.trans (below j ji h)
    by_cases ja : j ∈ a
    · exact after j ja ji h
    exact iff_of_false (fun v' => ja (typed ry.family v').1) (fun v' => ja (typed raw.family v').1)
  exact ⟨l,eq.symm ▸ lt,join.head⟩

theorem IndependentChart.emptySplice (hw : ZF V)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (mask : ∀ n, n ∈ S' ↔ n ∈ w ∧ HeadMask w I z o N k n) (zk : void k)
    (rx : val u r x) (ry : val v r y) :
    ∀ D, val p₅ r D ↔ val p y D := by
  have f := pair'.splice
  obtain ⟨l,rl⟩ := total f.openMap.fn (typed f.product.fst rx).1
  have join := (f.atPair rx ry).mp rl
  have eq : l = y := by
    apply graphValUnique hw join.1 (typed f.product.snd ry).2
    intro n t
    apply join.tail
    intro ns
    obtain ⟨_,i,_,_,_,ik⟩ := (mask n).mp ns
    exact zk i ik
  subst l
  intro D
  rw [pair'.snd]
  exact ⟨fun ⟨l,rl',ld⟩ => unique f.openMap.fn rl' rl ▸ ld,fun yd => ⟨y,rl,yd⟩⟩

theorem IndependentChart.startLocked (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) 
    (head' : ∀ n, n ∈ M ↔ n ∈ w ∧ HeadMask w I z o N i n)
    (zk : void k) (ia : i ∈ a) (ry : val p₄ r Y₀) (rt : val p₅ r Y₁)
    (dx : D₀ ∈ X) (ex : D₁ ∈ X) (left : RawBelow Y₀ D₀ i) (right' : RawBelow Y₁ D₁ i) :
    ∃ s, maps s w w ∧ Locks u v M r s ∧ val p₄ s D₀ ∧ val p₅ s D₁ := by
  have prod := pair'.splice.product
  obtain ⟨x,rx,xy⟩ := (pair'.fst _ _).mp ry
  obtain ⟨y,ry'⟩ := total prod.snd (typed prod.fst rx).1
  have yt := (pair'.emptySplice H mask zk rx ry' _).mp rt
  obtain ⟨l,ld,xl⟩ := chart.replaceHead H trees num bank head' ia xy dx left
  obtain ⟨m,mt,ym⟩ := chart.replaceHead H trees num bank head' ia yt ex right'
  obtain ⟨s,sl,sm⟩ := prod.pair l m (typed chart.fn ld).1 (typed chart.fn mt).1
  refine ⟨s,(typed prod.fst sl).1,?_,(pair'.fst _ _).mpr ⟨l,sl,ld⟩,
    (pair'.emptySplice H mask zk sl sm _).mpr mt⟩
  intro x' y' l' m' rx' ry'' sl' sm'
  cases unique prod.fst rx rx'
  cases unique prod.snd ry' ry''
  cases unique prod.fst sl sl'
  cases unique prod.snd sm sm'
  exact ⟨xl,ym⟩


end IU4102.Native
