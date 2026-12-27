import IU4102LockAllPatterns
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



theorem PhysicalChart.prefixJoin (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (xd : val p x D) (yt : val p y T) (near : Near w I z o N d D T)
    (join : FixedHead w x d y t) : val p t T := by
  obtain ⟨Z,tz⟩ := total chart.fn join.1
  have eq : T = Z := by
    apply chart.same H hw num bank yt tz
    intro j _
    by_cases jd : j ∈ d
    · have prof := (chart.near H hw num bank xd yt d).mp near j jd
      exact prof.symm.trans (digitProfileOfVal (fun v => join.head j v jd))
    exact digitProfileOfVal (fun v => (join.tail jd v).symm)
  exact eq.symm ▸ tz

theorem SlotDigits.join (before : SlotDigits w I z o N k U x y d) (later : SlotDigits w I z o N k U x G b)
    (join : FixedHead w y d G t) : SlotDigits w I z o N k U x t b := by
  intro j l n m c v jb pos ml src
  by_cases jd : j ∈ d
  · exact (join.head j v jd).symm.trans (before _ _ _ _ _ v jd pos ml src)
  exact (join.tail jd v).trans (later _ _ _ _ _ v jb pos ml src)

theorem CitesBottom.carry (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (zk : void k) (cites : CitesBottom w I z o N k u v r s U₀ U₁ d)
    (old₀ : val p₄ s Y₀) (old₁ : val p₅ s Y₁) (dw : d ∈ w)
    (all' : CitesBottom w I z o N k u v r q U₀ U₁ b)
    (new₀ : val p₄ q Y₂) (new₁ : val p₅ q Y₃)
    (near₀ : Near w I z o N d Y₀ Y₂) (near₁ : Near w I z o N d Y₁ Y₃) :
    ∃ s', SameWord s s' d ∧ val p₄ s' Y₂ ∧ val p₅ s' Y₃ ∧
      CitesBottom w I z o N k u v r s' U₀ U₁ b := by
  have prod := pair'.splice.product
  obtain ⟨x,sx,xy⟩ := (pair'.fst _ _).mp old₀
  obtain ⟨y,sy⟩ := total prod.snd (typed prod.fst sx).1
  have xy' := (pair'.emptySplice H mask zk sx sy _).mp old₁
  obtain ⟨l,ql,lz⟩ := (pair'.fst _ _).mp new₀
  obtain ⟨m,qm⟩ := total prod.snd (typed prod.fst ql).1
  have lz' := (pair'.emptySplice H mask zk ql qm _).mp new₁
  obtain ⟨t,gt,read⟩ := fixedHead H (typed prod.fst sx).2 d (typed prod.fst ql).2
  obtain ⟨h,gh,read'⟩ := fixedHead H (typed prod.snd sy).2 d (typed prod.snd qm).2
  have join := (read _).mpr rfl
  have join' := (read' _).mpr rfl
  obtain ⟨s',st,sh⟩ := prod.pair t h gt gh
  refine ⟨s',(prod.prefixEq _ _ _ _ _ _ _ sx sy st sh dw).mpr ⟨join.head,join'.head⟩,
    (pair'.fst _ _).mpr ⟨_,st,chart.prefixJoin H trees.nats num bank xy lz near₀ join⟩,
    (pair'.emptySplice H mask zk st sh _).mpr
      (chart.prefixJoin H trees.nats num bank xy' lz' near₁ join'),?_⟩
  intro x₀ x₁ t' h' rx ry st' sh'
  cases unique prod.fst st st'
  cases unique prod.snd sh sh'
  obtain ⟨a',b'⟩ := cites _ _ _ _ rx ry sx sy
  obtain ⟨c',d'⟩ := all' _ _ _ _ rx ry ql qm
  exact ⟨a'.join c' join,b'.join d' join'⟩


end IU4102.Native
