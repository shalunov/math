import IU4102OpenTailLift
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


theorem StreamMotion.cell (H : ZF V) (per : TreeAction w a L W U) (trees : AddressTrees w a L W)
    (ia : i ∈ a) (sp : TrialStream w I z o x b f) (sq : TrialStream w I z o y d h)
    (cx : TrialCell w I z o x i b r) (cy : TrialCell w I z o y i d s)
    (mv : StreamMotion w L W U i f h) : MovedCell w L W U i r s := by
  rcases mv with ⟨_,⟨zi,rfl⟩|⟨j,ji,row'⟩|⟨li,path⟩⟩
  · exact .inl ⟨zi,(cx.zeroRank H sp sq cy zi).symm⟩
  · have ja := trees.height.1 i ia j (succMem ji)
    refine .inr (.inl ⟨j,ji,?_⟩)
    intro l
    rw [cy.atStep ji l]
    constructor
    · rintro ⟨lw,zero⟩
      obtain ⟨k,kl⟩ := per.ontoAt ja lw
      have kw := (per.types kl).2.1
      obtain ⟨v,lv,zv⟩ := (sq.isZero lw).mp zero
      exact ⟨k,(cx.atStep ji k).mpr
        ⟨kw,(sp.isZero kw).mpr ⟨v,(row' k l v kl).mpr lv,zv⟩⟩,kl⟩
    rintro ⟨k,kr,kl⟩
    have lw := (per.types kl).2.2
    obtain ⟨kw,zero⟩ := (cx.atStep ji k).mp kr
    obtain ⟨v,kv,zv⟩ := (sp.isZero kw).mp zero
    exact ⟨lw,(sq.isZero lw).mpr ⟨v,(row' k l v kl).mp kv,zv⟩⟩
  · have ef := trialStreamUnique H sp (cx.atLimit li)
    have eh := trialStreamUnique H sq (cy.atLimit li)
    subst f
    subst h
    exact .inr (.inr ⟨li,path⟩)

theorem CodeMotion.cell (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (per : TreeAction w a L W U) (trees : AddressTrees w a L W) (chart : PhysicalChart w a I z o N X p)
    (gx : maps x w w) (mv : CodeMotion w I z o N L W U x y) (xd : val p x D) (yt : val p y T)
    (ml : rel U i m l) (mr : rel D i m r) (ls : rel T i l s) :
    MovedCell w L W U i r s := by
  obtain ⟨ia,mw,lw⟩ := per.types ml
  obtain ⟨b,mb⟩ := bank.slot ia mw
  obtain ⟨d,ld⟩ := bank.slot ia lw
  obtain ⟨f,gf,ef⟩ := trialStream H trees.nats num gx (bank.typeOf mb).2.2
  obtain ⟨h,_,eh⟩ := per.streamMotion H trees ia gf
  have step := (eh h).mpr rfl
  have sp := (ef f).mpr rfl
  have sq := mv.readColumn H num bank per trees gx ld ⟨m,b,f,ml,mb,sp,step⟩
  exact step.cell H per trees ia sp sq ((chart.cell bank xd mb).mp mr) ((chart.cell bank yt ld).mp ls)

theorem RawAfter.cell (same : RawAfter a D T k) (ia : i ∈ a) (ik : i ∉ k) :
    rel D i m v ↔ rel T i m v :=
  ⟨fun ⟨f,df,mv⟩ => ⟨f,(same i ia ik f).mp df,mv⟩,
    fun ⟨f,tf,mv⟩ => ⟨f,(same i ia ik f).mpr tf,mv⟩⟩

theorem CodeMotion.completed (H : ZF V) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (per : TreeAction w a L W U) (trees : AddressTrees w a L W) (chart : PhysicalChart w a I z o N X p)
    (gx : maps x w w) (mv : CodeMotion w I z o N L W U x y) (xd : val p x D) (yt : val p y T)
    (l : RawAfter a D D₀ k) (r' : RawAfter a T T₀ k)
    (move : DiagramMove w a L W U D₀ T₁) (rt : RawAddressData w a T₀)
    (pre : RawBelow T₁ T₀ k) : T₁ = T₀ := by
  apply graphValUnique H move.target.family rt.family
  intro i f
  by_cases ik : i ∈ k
  · exact pre i ik f
  by_cases ia : i ∈ a
  · suffices h' : ∀ n v, n ∈ w → rel T₁ i n v → rel T₀ i n v from
      rawByCells H move.target rt ia h' f
    intro n v nw nv
    obtain ⟨m,mn⟩ := per.ontoAt ia nw
    obtain ⟨s,ms⟩ := move.source.cellAt ia (per.types mn).2.1
    obtain ⟨b,nb⟩ := rt.cellAt ia nw
    have one := move.cell mn ms nv
    have two' := mv.cell H num bank per trees chart gx xd yt mn
      ((l.cell ia ik).mpr ms) ((r'.cell ia ik).mpr nb)
    obtain ⟨g,dg,gs⟩ := ms
    obtain ⟨_,_,read⟩ := per.cell H trees ia (typed (move.source.roster dg) gs).2
    exact (((read b).mp two').trans ((read v).mp one).symm) ▸ nb
  exact iff_of_false (fun h' => ia (typed move.target.family h').1)
    (fun h' => ia (typed rt.family h').1)


end IU4102.Native
