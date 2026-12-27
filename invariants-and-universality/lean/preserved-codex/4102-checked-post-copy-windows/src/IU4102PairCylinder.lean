import IU4102MarkedPaths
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



/-- Re-enter a cylinder of the full independent chart. The unused
prefix of the second input retains the old stream digits. -/
theorem IndependentChart.reopen (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : sub k a)
    (rd : val p₄ r D) (rt : val p₅ r T)
    (yx : Y ∈ X) (zx : Z ∈ X) (agree : RawBelow Y Z k)
    (bw : b ∈ w) (left : Near w I z o N b D Y) (right' : Near w I z o N b T Z) :
    ∃ s, maps s w w ∧ SameWord r s b ∧ val p₄ s Y ∧ val p₅ s Z := by
  obtain ⟨x,rx,xd⟩ := (pair'.fst r D).mp rd
  obtain ⟨y,ry,yt⟩ := (pair'.snd r T).mp rt
  obtain ⟨x',xy',ex⟩ := (chart.openCylinder H hw num bank xd yx b).mp left
  obtain ⟨y',yz,ey⟩ := (chart.openCylinder H hw num bank yt zx b).mp right'
  have prod := pair'.splice.product
  obtain ⟨t,rv⟩ := total prod.snd (typed prod.fst rx).1
  have mix := (pair'.splice.atPair rx rv).mp ry
  obtain ⟨t',gt,read⟩ := fixedHead H (typed prod.snd rv).2 S' (typed chart.fn yz).1
  have join := (read t').mpr rfl
  have et : SameWord t t' b := by
    intro l d lb
    by_cases ls : l ∈ S'
    · exact join.head l d ls
    exact (mix.tail ls d).symm.trans ((ey l d lb).trans (join.tail ls d).symm)
  obtain ⟨s,sx,st⟩ := prod.pair x' t' (typed chart.fn xy').1 gt
  have gs := (typed prod.fst sx).1
  obtain ⟨A,ta⟩ := total chart.fn gt
  obtain ⟨sr,get⟩ := pair'.evaluate H hw num bank chart mask ka sx st xy' ta
  obtain ⟨B',sb⟩ := total pair'.graphs.2 gs
  obtain ⟨low,high⟩ := get B' sb
  have eq : B' = Z := by
    have raw := (chart.space B').mp (typed pair'.graphs.2 sb).2
    have rz := (chart.space Z).mp zx
    apply graphValUnique H raw.family rz.family
    intro i f
    by_cases ia : i ∈ a
    · by_cases ik : i ∈ k
      · exact (low i ik f).symm.trans (agree i ik f)
      have same : ∀ j m n d, CellPosition w I z o N j i m n → (val t' j d ↔ val y' j d) :=
        fun _ _ _ d pos => join.tail (fun js => ik ((pos.head num bank mask).mp js)) d
      exact (high i ia ik f).symm.trans (chart.retain H hw num bank ta yz ia same f)
    exact iff_of_false (fun v' => ia (typed raw.family v').1) (fun v' => ia (typed rz.family v').1)
  exact ⟨s,gs,(prod.prefixEq _ _ _ _ _ _ _ rx rv sx st bw).mpr ⟨ex,et⟩,sr,eq ▸ sb⟩

structure PairWindow (w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ r b : V) : Prop where
  code₀ : val p₄ r Y₀
  code₁ : val p₅ r Y₁
  move₀ : DiagramMove w a L W U₀ D₀ Y₀
  move₁ : DiagramMove w a L W U₁ D₁ Y₁
  prefixEq : BankBelow U₀ U₁ k
  closed₀ : ParentsClosed w a L W S₀
  closed₁ : ParentsClosed w a L W S₁
  length : b ∈ w
  win₀ : RecordedWindow w L W I z o N S₀ U₀ D₀ b
  win₁ : RecordedWindow w L W I z o N S₁ U₁ D₁ b

theorem RecordedWindow.more (keep : KeepsAssignments S U U')
    (win : RecordedWindow w L W I z o N S U D b) : RecordedWindow w L W I z o N S U' D b := by
  intro j i t n jb pos
  obtain ⟨m,sm,mt,lower,paths⟩ := win j i t n jb pos
  refine ⟨m,sm,keep i m t sm mt,?_,paths⟩
  intro k ki
  obtain ⟨r,sr,rn⟩ := lower k ki
  exact ⟨r,sr,keep k r n sr rn⟩

end IU4102.Native
