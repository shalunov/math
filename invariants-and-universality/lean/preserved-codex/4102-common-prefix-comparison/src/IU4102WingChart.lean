import IU4102WingLabels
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

theorem RawBelow.trans (l : RawBelow D₀ D₁ k) (r' : RawBelow D₁ D₂ k) :
    RawBelow D₀ D₂ k := fun i ik f => (l i ik f).trans (r' i ik f)

theorem SplitChart.link (ch : SplitChart w I z o a D k π X p) (xy : val p x Y)
    (ik : i ≠ k) (m n : V) : LinkBit D i m n ↔ LinkBit Y i m n := by
  constructor
  · rintro ⟨f,⟨g,dg,mf⟩,nf⟩
    exact ⟨f,⟨g,(ch.away xy ik g).mp dg,mf⟩,nf⟩
  · rintro ⟨f,⟨g,dg,mf⟩,nf⟩
    exact ⟨f,⟨g,(ch.away xy ik g).mpr dg,mf⟩,nf⟩

theorem SplitChart.shared (ka : k ∈ a) (l : SplitChart w I z o a D₀ k h X A)
    (r' : SplitChart w I z o a D₁ k f X G)
    (mid : SharedLabels w a L W k c₁ True) (wing : WingLabels w c₀ c₁ f g h)
    (xy : val A x Y₀) (xz : val G x Y₁) : SharedData Y₀ Y₁ k c₀ c₁ := by
  intro m n sh v
  have nw : n ∈ w := by
    obtain ⟨_,_,rn⟩ := sh
    exact (typed mid.labels rn).2
  obtain ⟨b,nb⟩ := total r'.slots nw
  have mb := (wing.common m n sh b).mpr nb
  exact (l.atSlot ka xy mb).trans (r'.atSlot ka xz nb).symm

theorem SplitChart.coincidence (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (ka : k ∈ a)
    (l : SplitChart w I z o a D₀ k h X A)
    (r' : SplitChart w I z o a D₁ k f X G)
    (xy : val A x Y₀) (xz : val G x Y₁) (free : FreeColumns w I z o x)
    (mb : val h m b) (nd : val f n d) (mu : rel Y₀ k m u) (nv : rel Y₁ k n v) :
    u = v ↔ b = d :=
  free.noCollision H hw num (typed l.chart xy).1 (typed l.slots mb).2 (typed r'.slots nd).2
    ((l.atSlot ka xy mb).mp mu) ((r'.atSlot ka xz nd).mp nv)

theorem SplitChart.typedPair (H : ZF V) (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (l : SplitChart w I z o a D₀ k h X A)
    (r' : SplitChart w I z o a D₁ k f X G)
    (mid : SharedLabels w a L W k c₁ True) (wing : WingLabels w c₀ c₁ f g h)
    (seed : TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D₀ D₁) (xy : val A x Y₀) (xz : val G x Y₁) :
    TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ Y₀ Y₁ := by
  have ik : i ≠ k := fun e' => noSelfMem H k ((show k ∈ i from succMem ki) |> (fun a' => (show k ∈ k from Eq.mp (congrArg (fun r => k ∈ r) e') a')))
  have jk : j ≠ k := fun e' => noSelfMem H k (e' ▸ (ij k).mpr (.inl (succMem ki)))
  obtain ⟨pre,_,lc,rc,bc,le',re'⟩ := seed
  refine ⟨(l.before H xy).symm.trans (pre.trans (r'.before H xz)),
    l.shared ka r' mid wing xy xz,?_,?_,?_,?_,?_⟩
  · intro m n b mn col
    exact (l.link xy ik m b).symm.trans ((lc m n b mn col).trans (l.link xy ik n b))
  · intro m n b mn col
    exact (r'.link xz ik m b).symm.trans ((rc m n b mn col).trans (r'.link xz ik n b))
  · intro m n b d mn col
    exact (l.link xy ik m b).symm.trans ((bc m n b d mn col).trans (r'.link xz ik n d))
  · intro m n b mn col
    exact (l.link xy jk m b).symm.trans ((le' m n b mn col).trans (l.link xy jk n b))
  · intro m n b mn col
    exact (r'.link xz jk m b).symm.trans ((re' m n b mn col).trans (r'.link xz jk n b))

theorem SplitChart.rowInj (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (ka : k ∈ a)
    (l : SplitChart w I z o a D₀ k h X A) (xy : val A x Y₀) (free : FreeColumns w I z o x)
    (ih : inj h) (ry : RawAddressData w a Y₀) (ys : val Y₀ k S) : inj S := by
  intro m n b mb nb
  obtain ⟨d,md⟩ := total l.slots (typed (ry.roster ys) mb).1
  obtain ⟨e,ne⟩ := total l.slots (typed (ry.roster ys) nb).1
  have eq := (l.coincidence H hw num ka l xy xy free md ne ⟨S,ys,mb⟩ ⟨S,ys,nb⟩).mp rfl
  exact ih m n d md (eq.symm ▸ ne)


end IU4102.Native
