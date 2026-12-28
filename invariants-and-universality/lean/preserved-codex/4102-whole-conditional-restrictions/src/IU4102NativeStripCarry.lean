import IU4102NativeRelativeCandidates
import IU4102LockCarry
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



theorem FixedHead.commuteHeads
    (old : FixedHead w x S y A) (new' : FixedHead w l S m B)
    (left : FixedHead w x d l t) (right' : FixedHead w y d m h)
    (mixed : FixedHead w t S h c) : FixedHead w A d B c := by
  refine ⟨mixed.1,?_⟩
  intro j v
  by_cases jd : j ∈ d <;> by_cases js : j ∈ S
  · exact ((mixed.head j v js).symm.trans ((left.head j v jd).symm.trans (old.head j v js))).trans
      ⟨fun p => .inl ⟨jd,p⟩,fun p => (p.resolve_right fun q => q.1 jd).2⟩
  · exact ((mixed.tail js v).trans ((right'.head j v jd).symm.trans (old.tail js v).symm)).trans
      ⟨fun p => .inl ⟨jd,p⟩,fun p => (p.resolve_right fun q => q.1 jd).2⟩
  · exact ((mixed.head j v js).symm.trans ((left.tail jd v).trans (new'.head j v js))).trans
      ⟨fun p => .inr ⟨jd,p⟩,fun p => (p.resolve_left fun q => jd q.1).2⟩
  · exact ((mixed.tail js v).trans ((right'.tail jd v).trans (new'.tail js v).symm)).trans
      ⟨fun p => .inr ⟨jd,p⟩,fun p => (p.resolve_left fun q => jd q.1).2⟩

theorem CitesBottom.carryAtAnyRank (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (cites : CitesBottom w I z o N k u v r s U₀ U₁ d)
    (old₀ : val p₄ s Y₀) (old₁ : val p₅ s Y₁) (dw : d ∈ w)
    (all' : CitesBottom w I z o N k u v r q U₀ U₁ b)
    (new₀ : val p₄ q Y₂) (new₁ : val p₅ q Y₃)
    (near₀ : Near w I z o N d Y₀ Y₂) (near₁ : Near w I z o N d Y₁ Y₃) :
    ∃ s', SameWord s s' d ∧ val p₄ s' Y₂ ∧ val p₅ s' Y₃ ∧
      CitesBottom w I z o N k u v r s' U₀ U₁ b := by
  have prod := pair'.splice.product
  obtain ⟨x,sx,xy⟩ := (pair'.fst _ _).mp old₀
  obtain ⟨y,sy⟩ := total prod.snd (typed prod.fst sx).1
  obtain ⟨A,sa,aY⟩ := (pair'.snd _ _).mp old₁
  obtain ⟨l,ql,lz⟩ := (pair'.fst _ _).mp new₀
  obtain ⟨m,qm⟩ := total prod.snd (typed prod.fst ql).1
  obtain ⟨B,qb,bY⟩ := (pair'.snd _ _).mp new₁
  obtain ⟨t,gt,read⟩ := fixedHead H (typed prod.fst sx).2 d (typed prod.fst ql).2
  obtain ⟨h,gh,read'⟩ := fixedHead H (typed prod.snd sy).2 d (typed prod.snd qm).2
  have join := (read _).mpr rfl
  have join' := (read' _).mpr rfl
  obtain ⟨s',st,sh⟩ := prod.pair t h gt gh
  obtain ⟨c,sc⟩ := total pair'.splice.openMap.fn (typed prod.fst st).1
  have right' := ((pair'.splice.atPair sx sy).mp sa).commuteHeads
    ((pair'.splice.atPair ql qm).mp qb) join join' ((pair'.splice.atPair st sh).mp sc)
  refine ⟨s',(prod.prefixEq _ _ _ _ _ _ _ sx sy st sh dw).mpr ⟨join.head,join'.head⟩,
    (pair'.fst _ _).mpr ⟨_,st,chart.prefixJoin H trees.nats num bank xy lz near₀ join⟩,
    (pair'.snd _ _).mpr ⟨c,sc,chart.prefixJoin H trees.nats num bank aY bY near₁ right'⟩,?_⟩
  intro x₀ x₁ t' h' rx ry st' sh'
  cases unique prod.fst st st'
  cases unique prod.snd sh sh'
  obtain ⟨a',b'⟩ := cites _ _ _ _ rx ry sx sy
  obtain ⟨c',d'⟩ := all' _ _ _ _ rx ry ql qm
  exact ⟨a'.join c' join,b'.join d' join'⟩


#print axioms CitesBottom.carryAtAnyRank
end IU4102.Native
