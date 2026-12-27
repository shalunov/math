import IU4102FusionBlockedWindow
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



/-- A cylinder selected in the section carries a permanent witness
for a specified open requirement. -/
def Served (w D n x b : V) : Prop :=
  b ∈ w ∧ ∀ y, maps y w w → SameWord x y b → row D n y

def Locks (u v S r s : V) : Prop :=
  ∀ x y l m, val u r x → val v r y → val u s l → val v s m → SameWord x l S ∧ SameWord y m S

def SafeSection (w u v S D r : V) : Prop :=
  ∀ s b n, maps s w w → Locks u v S r s → b ∈ w → n ∈ w →
  ∃ t d, maps t w w ∧ Locks u v S r t ∧ SameWord s t b ∧ sub b d ∧ Passes w D t ∧ Served w D n t d

theorem Locks.refl (prod : StreamProduct w u v) (S r : V) : Locks u v S r r := by
  intro x y l m rx ry rl rm
  cases unique prod.fst rx rl
  cases unique prod.snd ry rm
  exact ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

theorem RealTests.serve (H : ZF V) (hw : omega w) (tests : RealTests w D)
    (pass : Passes w D r) (bw : b ∈ w) (nw : n ∈ w) :
    ∃ d, sub b d ∧ Served w D n r d := by
  obtain ⟨A,na,ra⟩ := pass _ nw
  obtain ⟨l,lw,inside⟩ := (typed tests na).2.2.1 _ ra
  obtain ⟨d,dw,bd,ld⟩ := jointLength H hw bw lw
  exact ⟨d,bd,dw,fun y gy ry => ⟨A,na,inside y gy (ry.cut ld)⟩⟩

theorem PairedSection.safe (H : ZF V) (hw : omega w) (ad : AD w) (prod : StreamProduct w u v)
    (tests : RealTests w D) (rx : val u r x) (ry : val v r y)
    (sec : PairedSection w u v S D x y) : SafeSection w u v S D r := by
  obtain ⟨T,gt,lift'⟩ := sec
  intro s b n gs locks bw nw
  obtain ⟨s',gs',ss',pass⟩ := passInWord H hw ad gt gs bw
  obtain ⟨a₀,sa⟩ := total prod.fst gs
  obtain ⟨a₁,sb⟩ := total prod.snd gs
  obtain ⟨b₀,sp⟩ := total prod.fst gs'
  obtain ⟨b₁,sq⟩ := total prod.snd gs'
  obtain ⟨ha,hb⟩ := locks _ _ _ _ rx ry sa sb
  obtain ⟨ap,bq⟩ := (prod.prefixEq _ _ _ _ _ _ _ sa sb sp sq bw).mp ss'
  obtain ⟨t,l,m,tl,tm,jl,jm,pt⟩ := lift' _ _ _ sp sq pass
  obtain ⟨d,bd,served⟩ := tests.serve H hw pt bw nw
  have word {x a p l : V} (lock : SameWord x a S) (eq : SameWord a p b)
      (join : FixedHead w x S p l) : SameWord a l b := by
    intro i j ib
    by_cases is' : i ∈ S
    · exact (lock _ _ is').symm.trans (join.head _ _ is')
    exact (eq i j ib).trans (join.tail is' j).symm
  refine ⟨t,d,(typed prod.fst tl).1,?_,(prod.prefixEq _ _ _ _ _ _ _ sa sb tl tm bw).mpr
    ⟨word ha ap jl,word hb bq jm⟩,bd,pt,served⟩
  intro x' y' l' m' rx' ry' tl' tm'
  cases unique prod.fst rx rx'
  cases unique prod.snd ry ry'
  cases unique prod.fst tl tl'
  cases unique prod.snd tm tm'
  exact ⟨jl.head,jm.head⟩

theorem StreamProduct.safeSections (H : ZF V) (hw : omega w) (ad : AD w)
    (prod : StreamProduct w u v) (tests : RealTests w D) (S : V) :
    ∃ A, RealTests w A ∧ ∀ r, maps r w w → Passes w A r → SafeSection w u v S D r := by
  obtain ⟨A,ga,get⟩ := prod.pairedSections H hw ad S tests
  refine ⟨A,ga,?_⟩
  intro r gr pa
  obtain ⟨x,rx⟩ := total prod.fst gr
  obtain ⟨y,ry⟩ := total prod.snd gr
  exact (get _ _ _ rx ry pa).safe H hw ad prod tests rx ry


theorem IndependentChart.lockedRows (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (mask : ∀ n, n ∈ S ↔ n ∈ w ∧ HeadMask w I z o N i n)
    (ia : i ∈ a) (ha : ord a) (locks : Locks u v S r s)
    (r₀ : val p₄ r D₀) (r₁ : val p₅ r D₁) (s₀ : val p₄ s Y₀) (s₁ : val p₅ s Y₁) :
    RawBelow D₀ Y₀ i ∧ RawBelow D₁ Y₁ i := by
  obtain ⟨x,rx,xd⟩ := (pair'.fst _ _).mp r₀
  obtain ⟨y,ry,yd⟩ := (pair'.snd _ _).mp r₁
  obtain ⟨x',sx,xt⟩ := (pair'.fst _ _).mp s₀
  obtain ⟨y',sy,yt⟩ := (pair'.snd _ _).mp s₁
  have prod := pair'.splice.product
  obtain ⟨l,rl⟩ := total prod.snd (typed prod.fst rx).1
  obtain ⟨m,sm⟩ := total prod.snd (typed prod.fst sx).1
  obtain ⟨xx,lm⟩ := locks _ _ _ _ rx rl sx sm
  have h₀ := (pair'.splice.atPair rx rl).mp ry
  have h₁ := (pair'.splice.atPair sx sm).mp sy
  have yy : SameWord y y' S := by
    intro n b ns
    by_cases ns' : n ∈ S'
    · exact (h₀.head n b ns').symm.trans ((xx _ _ ns).trans (h₁.head n b ns'))
    exact (h₀.tail ns' b).trans ((lm _ _ ns).trans (h₁.tail ns' b).symm)
  exact ⟨fun j ji => chart.retain H hw num bank xd xt (ha.1 i ia j ji)
    (fun _ _ _ _ pos => xx _ _ ((pos.head num bank mask).mpr ji)),
    fun j ji => chart.retain H hw num bank yd yt (ha.1 i ia j ji)
    (fun _ _ _ _ pos => yy _ _ ((pos.head num bank mask).mpr ji))⟩

theorem PreparedSide.throughSplit (H : ZF V) (ha : ord a) (ij : succ i j) (ia : i ∈ a)
    (prep : PreparedSide w a L W k i j l c p q e D₀ U Y₀) : RawBelow D₀ Y₀ i := by
  obtain ⟨_,_,_,_,_,_,left,right'⟩ := prep.copies
  intro r ri f
  have ni : r ≠ i := by intro eq; subst r; exact noSelfMem H _ ri
  have nj : r ≠ j := by
    intro eq
    subst r
    exact noSelfMem H _ ((ordMember ha ia).1 _ ri _ (succMem ij))
  exact (left.2.1 r ni f).trans (right'.2.1 r nj f)

/-- The test is fixed before the supply is used. Unchanged lower
rows transfer from the initial code to both post-copy endpoints. -/
theorem IndependentChart.sectionSchedule (H : ZF V) (trees : AddressTrees w a L W)
    (ad : AD w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (pair' : IndependentChart w X p u v S' g p₄ p₅)
    (ia : i ∈ a) (ij : succ i j) (tests : RealTests w D) :
    ∃ S A, RealTests w A ∧ (∀ n, n ∈ S ↔ n ∈ w ∧ HeadMask w I z o N i n) ∧
      ∀ r, maps r w w → Passes w A r → SafeSection w u v S D r ∧
      ∀ k l c₃ c₄ p₂ p₃ q₂ q₃ e₂ e₃ D₀ D₁ Y₀ Y₁ U₀ U₁,
        val p₄ r Y₀ → val p₅ r Y₁ →
        PreparedSide w a L W k i j l c₃ p₂ q₂ e₂ Y₀ U₀ D₀ →
        PreparedSide w a L W k i j l c₄ p₃ q₃ e₃ Y₁ U₁ D₁ →
        ∀ s Z₀ Z₁, Locks u v S r s → val p₄ s Z₀ → val p₅ s Z₁ →
        RawBelow D₀ Z₀ i ∧ RawBelow D₁ Z₁ i := by
  obtain ⟨S,mask⟩ := headMask H w I z o N i
  obtain ⟨A,ga,safe⟩ := pair'.splice.product.safeSections H trees.nats ad tests S
  refine ⟨S,A,ga,mask,?_⟩
  intro r gr pa
  refine ⟨safe r gr pa,?_⟩
  intro k l c₃ c₄ p₂ p₃ q₂ q₃ e₂ e₃ D₀ D₁ Y₀ Y₁ U₀ U₁ r₀ r₁ left right' s Z₀ Z₁ keep s₀ s₁
  obtain ⟨low,high⟩ := pair'.lockedRows H trees.nats num bank chart mask ia trees.height keep r₀ r₁ s₀ s₁
  exact ⟨(left.throughSplit H trees.height ij ia).symm.trans low,
    (right'.throughSplit H trees.height ij ia).symm.trans high⟩

end IU4102.Native
