import IU4102JointKeepCells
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

def MovingSections (w I z o k h f V₀ V₁ T x : V) : Prop :=
  ∀ π, LocalPermutation w π → ∃ y r, DigitMotion w I z o π r ∧
    ReadCoordinates w r x y ∧ FullSection w I z o k h f V₀ V₁ T y

set_option maxHeartbeats 1500000 in
theorem MovingSections.allActions (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p) (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁) (ka : k ∈ a) (zk : void k)
    (ki : succ k i) (ij : succ i j) (mid : SharedLabels w a L W k c₀ True)
    (gh : WingLabels w c₃ c₀ f g h) (gf : maps f w w) (fi : inj f) (fg : ApartRows f g) (wing : LabelRead w I z o k h D₀ x) (centre : LabelRead w I z o k f D₂ x)
    (sections : MovingSections w I z o k h f V₀ V₁ T x) :
    ActionSections w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁ T D₀ D₂ := by
  intro U₀ U Y₀ Y s d b banks left right' sy₀ sy dw bw
  obtain ⟨l,lw,all'⟩ := slotBound H hw num bank dw
  obtain ⟨c,cw,lc,bc⟩ := jointLength H hw lw bw
  obtain ⟨π,per,lsh,rsh⟩ := banks.bothMoves H hw gh gf fi fg cw
  obtain ⟨y,r,dig,read,yes⟩ := sections _ per
  obtain ⟨yl,yr,seed⟩ := (full.exactRange _ _).mp ⟨s,sy₀,sy⟩
  obtain ⟨A,sp₀⟩ := splitChart H hw num chart.space yl k gh.labels
  obtain ⟨C,sp⟩ := splitChart H hw num chart.space yr k gf
  obtain ⟨Y₁,yy₁⟩ := total sp₀.chart read.1
  obtain ⟨Y₂,yy₂⟩ := total sp.chart read.1
  have all'' : ∀ j i m n, j ∈ d → CellPosition w I z o N j i m n → m ∈ c ∧ n ∈ c :=
    fun _ _ _ _ jd pos => ⟨lc _ (all' _ _ _ _ jd pos).1,lc _ (all' _ _ _ _ jd pos).2⟩
  obtain ⟨marks₀,near₀⟩ := sp₀.fixedBlock H hw ka chart yy₁ cw
    (wing.moved H hw num zk ka gh.labels left dig read lsh) all''
  obtain ⟨marks,near⟩ := sp.fixedBlock H hw ka chart yy₂ cw
    (centre.moved H hw num zk ka gf right' dig read rsh) all''
  have pair' := sp₀.typedPair H ka ki ij sp mid gh seed yy₁ yy₂
  have in₀ := (typed sp₀.chart yy₁).2
  have in₁ := (typed sp.chart yy₂).2
  obtain ⟨t,_,st,ty₁,ty₂⟩ := full.reopen _ _ _ _ _ _ sy₀ sy in₀ in₁ pair' dw near₀ near
  have den := yes.dense H hw num chart full ka zk gh.labels gf in₀ in₁ read.1
    (sp₀.produces ka yy₁) (sp.produces ka yy₂)
  obtain ⟨q,Z₀,Z,gq,tq,pass,qz₀,qz,eq₀,eq⟩ :=
    den _ _ _ _ ty₁ ty₂ (fun _ => Iff.rfl) (fun _ => Iff.rfl) dw
  exact ⟨q,Z₀,Z,gq,st.trans tq,pass,qz₀,qz,marks₀.weaken bc eq₀,marks.weaken bc eq⟩


end IU4102.Native
